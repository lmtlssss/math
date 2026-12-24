#!/usr/bin/env python3
"""A complete reading, drawn at the four stations of the XOR circuit."""
import sys, math, hashlib, json
from itertools import product
from pathlib import Path
root=Path(__file__).resolve().parent
preview="preview" in sys.argv
data=[]
for r,s,z in product((0,1),repeat=3):
    stages=[z,z^r,z^r^s,z^r,z]
    assert stages[-1]==z and stages[2]==(r+s+z)%2
    data.append(dict(ports=[r,s,z],stages=stages,answer=stages[2]))
for b in [0,1]:
    support=[a['ports'] for a in data if a['answer']==b]
    for i in range(3):
        assert len({tuple(a[:i]+a[i+1:]) for a in support})==4
for j in range(5):
    assert len({tuple(d['ports'][:2]+[d['stages'][j]]) for d in data})==8
evidence=dict(schema="mathematics.figure.evidence.v1",
    figure="ternary braiding of ordered dimensions / a complete reading",
    author="🜘lmtlssss🜐",generator="visual/build_scene.py",exact_data=data,
    exact_data_sha256=hashlib.sha256(json.dumps(data,sort_keys=True).encode()).hexdigest())
report=json.dumps(evidence,indent=2,ensure_ascii=False)+"\n"
(root/"evidence.json").write_text(report,encoding="utf-8")
try:
    import bpy
    from mathutils import Vector
except ImportError:
    sys.exit(0)


bpy.ops.wm.read_factory_settings(use_empty=True)
scene = bpy.context.scene
scene.render.engine = "CYCLES"
scene.cycles.samples = 8 if preview else 28
scene.cycles.use_denoising = False
scene.render.resolution_x = 3840
scene.render.resolution_y = 2160
scene.render.resolution_percentage = 25 if preview else 100
scene.render.image_settings.file_format = "PNG"
scene.render.image_settings.color_mode = "RGB"
scene.render.dither_intensity = 0.0
scene.render.image_settings.compression = 90
scene.render.threads_mode = "FIXED"
scene.render.threads = 4

scene.view_settings.view_transform = "Standard"
scene.world = bpy.data.worlds.new("graphite")
if bpy.app.version < (5, 0, 0):
    scene.world.use_nodes = True
scene.world.node_tree.nodes.get("Background").inputs["Color"].default_value = (
    .00399, .0065, .0098, 1)
out = root.parent / "figures"
out.mkdir(exist_ok=True)
output = out / ("study.png" if preview else "00-cover-4k.png")
scene.render.filepath = str(output)

az, el = math.radians(19), math.radians(38)
view = Vector((math.sin(az)*math.cos(el), -math.cos(az)*math.cos(el), math.sin(el)))
right = Vector((math.cos(az), math.sin(az), 0))
up = view.cross(right)
z_axis, u, v = Vector((0, 0, 1)), Vector((1, 0, 0)), Vector((0, 1, 0))
scale = 8.75
px = scale / 3840
data = bpy.data.cameras.new("axonometric projection")
data.type = "ORTHO"
data.ortho_scale = scale
cam = bpy.data.objects.new(data.name, data)
cam.location = view * 32 + z_axis * 1.5
cam.rotation_euler = (-view).to_track_quat("-Z", "Y").to_euler()
scene.collection.objects.link(cam)
scene.camera = cam


def ink(name, color):
    mat = bpy.data.materials.new(name)
    mat.diffuse_color = tuple(color) + (1,)
    if bpy.app.version < (5, 0, 0):
        mat.use_nodes = True
    nodes = mat.node_tree.nodes
    nodes.clear()
    source = nodes.new("ShaderNodeEmission")
    source.inputs["Color"].default_value = tuple(color) + (1,)
    target = nodes.new("ShaderNodeOutputMaterial")
    mat.node_tree.links.new(source.outputs[0], target.inputs[0])
    return mat


def bundle(name):
    collection = bpy.data.collections.new(name)
    scene.collection.children.link(collection)
    return collection


def lines(group, name, paths, material, radius, closed=False):
    curve = bpy.data.curves.new(name, "CURVE")
    curve.dimensions = "3D"
    curve.bevel_depth = radius * px
    curve.bevel_resolution = 2
    curve.use_fill_caps = True
    for path in paths:
        spline = curve.splines.new("POLY")
        spline.points.add(len(path) - 1)
        spline.points.foreach_set("co", [a for p in path for a in (*p, 1)])
        spline.use_cyclic_u = closed
    obj = bpy.data.objects.new(name, curve)
    group.objects.link(obj)
    curve.materials.append(material)


def ring(p, r, a=u, b=v, count=144):
    return [p + r * (a*math.cos(2*math.pi*i/count) + b*math.sin(2*math.pi*i/count))
            for i in range(count)]


def disk(group, name, p, r, material, a=right, b=up):
    verts = ring(p, r * px, a, b, 64)
    mesh = bpy.data.meshes.new(name)
    mesh.from_pydata(verts, [], [list(range(len(verts)))])
    obj = bpy.data.objects.new(name, mesh)
    group.objects.link(obj)
    mesh.materials.append(material)


def dashes(a, b, step=.04):
    count = max(1, round((b - a).length / step))
    return [[a.lerp(b, i/count), a.lerp(b, (i+.5)/count)] for i in range(count)]


graphite = ink("ground", (.00399, .0065, .0098))
slate = ink("datum", (.042, .08, .105))
grid = ink("cube", (.136, .245, .30))
ivory = ink("projected mass", (.83, .91, .92))
cyan = ink("even", (.41, .84, .95))
gold = ink("odd", (.98, .71, .32))
blue = ink("even / far", (.135, .385, .485))
bronze = ink("odd / far", (.55, .32, .12))
white = ink("registration", (.56, .66, .72))


# Each plate is a projection of four closed curves. The angular coordinate
# counts gates. Radius indexes the two untouched bits. Height carries the
# reversible third bit at the nodes. Between gates a smooth guide connects
# the discrete states, without assigning a quantum probability to the curve.
away=Vector((-right.y,right.x,0))
for bit in (0,1):
    group=bundle(("even","odd")[bit])
    face,back=((cyan,blue),(gold,bronze))[bit]
    origin=right*((bit-.5)*4.12)+z_axis*1.5
    def point(t,r,z):
        a=math.pi*(t/2-.33)
        return origin+r*(math.cos(a)*right+math.sin(a)*away)+z*z_axis
    lines(group,"equator",[ring(origin,1.79,right,away,300)],grid,1.15,True)
    lines(group,"inner scale",[ring(origin,.43,right,away)],grid,.85,True)
    lines(group,"axis",dashes(origin-z_axis*1.39,origin+z_axis*1.39),white,.78)
    for sign in (-1,1):
        tip=origin+z_axis*sign*1.39
        lines(group,"bearing",[ring(tip,.062,right,away)],white,.96,True)
        disk(group,"pin",tip,7,ivory,right,away)
        lines(group,"limit",[ring(origin+z_axis*.74*sign,1.79,right,away,340)],slate,.88,True)
    lines(group,"ticks",[[point(j/48,1.79,0),point(j/48,1.79+(.113 if j%12==0 else .056 if j%3==0 else .023),0)] for j in range(192)],white,.82)
    for j in range(4):
        lines(group,"radial datum",[[point(j,.29,0),point(j,1.94,0)]],grid,1.15)
        lines(group,"register",[ring(point(j,1.93,0),.043,right,away)],white,.9,True)
    for d in evidence["exact_data"]:
        if d["answer"]!=bit: continue
        r,s,z=d["ports"]
        R=.68+.315*(2*r+s)
        stations=d["stages"]
        lines(group,"reference",[ring(origin,R,right,away,256)],slate,.95,True)
        for j in range(4):
            path=[]
            for k in range(129):
                f=k/128
                h=stations[j]+(stations[j+1]-stations[j])*(1-math.cos(f*math.pi))/2
                path.append(point(j+f,R,1.48*(h-.5)))
            lines(group,"clearance",[[p-view*.026 for p in path]],graphite,7.0)
            lines(group,"strand",[path],face if j!=1 else back,3.35)
            p=path[0]
            foot=point(j,R,0)
            lines(group,"projection",dashes(foot,p),grid,.95)
            disk(group,"datum",foot,6,ivory,right,away)
            disk(group,"seat",p+view*.021,18,graphite)
            disk(group,"point",p+view*.026,10,ivory if j==2 else face)
            lines(group,"collar",[ring(p+view*.028,17*px,right,up)],ivory if j==2 else face,1.4,True)
            if j==2: lines(group,"readout",[ring(p+view*.029,24*px,right,up)],white,1.05,True)
    lines(group,"zero",[ring(origin,.142,right,away)],white,1.22,True)
    disk(group,"origin",origin,11,face,right,away)
scene["figure"] = evidence["figure"]
scene["author"] = evidence["author"]
scene["exact_data_sha256"] = evidence["exact_data_sha256"]
bpy.data.texts.new("evidence.json").write(report)
if not preview:
    bpy.context.preferences.filepaths.save_version = 0
    scene.render.filepath = "//../figures/00-cover-4k.png"
    bpy.ops.wm.save_as_mainfile(filepath=str(root / "ternary.blend"), compress=True)
    scene.render.filepath = str(output)
bpy.ops.render.render(write_still=True)
print("complete", output.name, flush=True)
