#!/usr/bin/env python3
"""Hyper-organization via bijective abilitesophi. The same four shadows.

Rebuild with blender -b -P visual/build_scene.py
Append -- preview to render a quarter-size study without saving the blend.
Run with plain python3 for the exact geometry receipt alone.

The first two bits specify the floor position. The third selects the height.
A narrow line drops from each occupied vertex to its footprint. Both floors
receive the same four points. No faces or edges enter the probability mass.
"""

import hashlib
import json
import math
import sys
from itertools import combinations, product
from pathlib import Path


root = Path(__file__).resolve().parent
preview = "--" in sys.argv and "preview" in sys.argv[sys.argv.index("--") + 1:]
cube = list(product((0, 1), repeat=3))
sides = [[p for p in cube if sum(p) % 2 == bit] for bit in range(2)]


def require(ok, label):
    if not ok:
        raise ValueError(label)


def distance2(a, b):
    return sum((u - v) ** 2 for u, v in zip(a, b))


def shadow(points, axes):
    cells = list(product((0, 1), repeat=len(axes)))
    image = [tuple(p[i] for i in axes) for p in points]
    return [image.count(cell) for cell in cells]


require(set(sides[0]).isdisjoint(sides[1]), "overlap")
require(sorted(sides[0] + sides[1]) == cube, "partition")
counts = {}
for k in range(1, 4):
    for axes in combinations(range(3), k):
        key = "".join("xyz"[i] for i in axes)
        counts[key] = [shadow(side, axes) for side in sides]
        if k < 3:
            require(counts[key] == [[4 // 2**k] * 2**k] * 2, key)
        else:
            require(counts[key][0] != counts[key][1], "full support")
for side in sides:
    require([distance2(a, b) for a, b in combinations(side, 2)] == [2] * 6,
            "irregular tetrahedron")
require([(x, y, 1 - z) for x, y, z in sides[0]] == sides[1], "reflection")
exact = {
    "even": sides[0], "odd": sides[1],
    "cell_counts_even_then_odd_lexicographic": counts,
    "squared_edge_lengths_in_unit_cube": [2] * 6,
    "display_scale": 2, "display_floor_z": 0, "display_heights": [1, 3],
}
evidence = {
    "schema": "mathematics.figure.evidence.v1",
    "figure": "hyper-organization via bijective abilitesophi / the same four shadows",
    "author": "🜘lmtlssss🜐",
    "generator": "visual/build_scene.py",
    "facts": [
        {"id": "g1", "statement": "even and odd supports partition the cube", "count": 8},
        {"id": "g2", "statement": "both tetrahedra are regular", "count": 2},
        {"id": "g3", "statement": "all single and pair projections agree", "count": 6},
        {"id": "g4", "statement": "changing the height bit exchanges the two supports", "count": 4},
    ],
    "exact_data": exact,
    "exact_data_sha256": hashlib.sha256(
        json.dumps(exact, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest(),
}
report = json.dumps(evidence, ensure_ascii=False, indent=2) + "\n"
(root / "evidence.json").write_text(report, encoding="utf-8")
print("integer geometry verified", flush=True)

try:
    import bpy
    from mathutils import Vector
except ImportError:
    sys.exit(0)


bpy.ops.wm.read_factory_settings(use_empty=True)
scene = bpy.context.scene
scene.render.engine = "BLENDER_EEVEE"
scene.render.resolution_x = 3840
scene.render.resolution_y = 2160
scene.render.resolution_percentage = 25 if preview else 100
scene.render.image_settings.file_format = "PNG"
scene.render.image_settings.color_mode = "RGB"
scene.render.dither_intensity = 0.0
scene.render.image_settings.compression = 90
scene.render.threads_mode = "FIXED"
scene.render.threads = 4
scene.eevee.taa_render_samples = 12 if preview else 48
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

az, el = math.radians(19), math.radians(19.5)
view = Vector((math.sin(az)*math.cos(el), -math.cos(az)*math.cos(el), math.sin(el)))
right = Vector((math.cos(az), math.sin(az), 0))
up = view.cross(right)
z_axis, u, v = Vector((0, 0, 1)), Vector((1, 0, 0)), Vector((0, 1, 0))
scale = 8.3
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

for index, name in enumerate(("even", "odd")):
    group = bundle(name + " / tetrahedron")
    floor = bundle(name + " / projection")
    face, back = ((cyan, blue), (gold, bronze))[index]
    origin = right * (-1.8 if index == 0 else 1.8)
    position = {p: origin + Vector((2*p[0]-1, 2*p[1]-1, 2*p[2]+1)) for p in cube}
    vertices = [position[p] for p in sides[index]]
    drops = []
    marks = []
    for p in vertices:
        xy = Vector((p.x, p.y, 0))
        drops.extend(dashes(xy, p))
        marks.append(xy)
        disk(floor, "shadow / unit mass", xy, 19, ivory, u, v)
    lines(floor, "parallel rays", drops, white, .88)
    lines(floor, "shadow / sockets", [ring(p, .073) for p in marks], white, .9, True)
    lines(floor, "circumcircle", [ring(origin, math.sqrt(2), count=256)], grid, 1.05, True)
    lines(floor, "one unit", [ring(origin, 1, count=240)], slate, .7, True)
    ticks = []
    for i in range(120):
        angle = math.pi * i / 60
        ray = u*math.cos(angle) + v*math.sin(angle)
        ticks.append([origin + ray*1.448, origin + ray*(1.53 if i % 15 == 0 else 1.48)])
    lines(floor, "registration / angular", ticks, grid, .8)
    lines(floor, "shadow / square", [[a, b] for a, b in combinations(marks, 2)
                                     if (a - b).length < 2.1], white, 1.2)
    lines(floor, "axes", [[origin - axis*1.57, origin + axis*1.57]
                          for axis in (u, v)], grid, .75)
    lines(floor, "origin", [ring(origin, .085)], white, .85, True)
    lines(group, "cube / twelve edges", [[position[a], position[b]]
          for a, b in combinations(cube, 2) if distance2(a, b) == 1], grid, 1.25)
    for p in cube:
        point = position[p]
        if p not in sides[index]:
            disk(group, "absent / center", point + view*.01, 8, graphite)
            lines(group, "absent / rim", [ring(point + view*.013, 8*px, right, up)], white, 1.2, True)
        else:
            disk(group, "occupied / collar", point + view*.035, 23, graphite)
            disk(group, "occupied / core", point + view*.042, 14, face)
            lines(group, "occupied / rim", [ring(point + view*.043, 22*px, right, up)], face, 1.55, True)
    for a, b in combinations(vertices, 2):
        far = ((a + b)*.5 - origin - 2*z_axis).dot(view) < 0
        lines(group, "edge / separation", [[a - .023*view, b - .023*view]], graphite, 6)
        lines(group, "edge / chord", [[a, b]], back if far else face, 2.5 if far else 3.2)

scene["figure"] = evidence["figure"]
scene["author"] = evidence["author"]
scene["exact_data_sha256"] = evidence["exact_data_sha256"]
bpy.data.texts.new("evidence.json").write(report)
if not preview:
    bpy.context.preferences.filepaths.save_version = 0
    scene.render.filepath = "//../figures/00-cover-4k.png"
    bpy.ops.wm.save_as_mainfile(filepath=str(root / "abilitesophi.blend"), compress=True)
    scene.render.filepath = str(output)
bpy.ops.render.render(write_still=True)
print("complete", output.name, flush=True)
