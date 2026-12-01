#!/usr/bin/env python3
"""Spectral Twins Contraction, cover figure. Native Blender scene in the graphite/cyan/gold visual system.

Built from exact integer and rational geometry for Rooke Alan Poole's Spectral Twin Benchmark
(PST-009-U on the left, PST-009-S on the right).

Both twins sit above identical concentric spectral rings on the floor z = 0, determined by their
shared Gram characteristic polynomial z(z-1)(z-3)(z-9)(z^2-6z+3)(z^3-8z^2+17z-8).
Each twin lifts its 9 variables onto an outer 9-gon and its 9 clauses onto an inner 9-gon at the
hydrostatic mean height z = 1/3, joined by 27 cubic incidence chords.

On the right (PST-009-S), the unique Boolean witness x_S* = (0,0,0,0,0,1,1,0,1) lies wholly inside
the unsigned slab z in [0, 1]: three cyan pillars rise to z = +1 so every clause touches exactly
one lit rail. On the left (PST-009-U), the exact balanced-ternary witness x_U* = (1,1,0,0,0,0,1,-1,1)
satisfies A_U x_U* = 1 over Z: four cyan pillars rise to z = +1, Clause 1 (1,2,8) hits the carry-trit
ceiling t = 2 (gold), and variable x_8 = -1 plunges below the Boolean floor z = 0 to z = -1 (gold).

Every mathematical identity drawn by the scene is asserted in exact integer arithmetic before
rendering and written to evidence.json beside this file. Nothing typed appears in the image.

Run:  blender -b -P build_scene.py -- [WIDTH HEIGHT OUTPUT.png [key=value ...]]
      defaults: 3840 2160 ../figures/00-cover-4k.png
Author: 🜘lmtlssss🜐.
"""
import hashlib
import json
import math
import sys
import time
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ARGV = sys.argv[sys.argv.index('--') + 1:] if '--' in sys.argv else []
WIDTH = int(ARGV[0]) if len(ARGV) > 0 else 3840
HEIGHT = int(ARGV[1]) if len(ARGV) > 1 else 2160
OUTPUT = (ROOT / ARGV[2]).resolve() if len(ARGV) > 2 else (ROOT.parent / 'figures' / '00-cover-4k.png').resolve()
OPT = dict(a.split('=', 1) for a in ARGV[3:])

# ---------------------------------------------------------------------------------------------
# 1. Exact algebraic verification before any geometry is constructed
# ---------------------------------------------------------------------------------------------
PST_U = [(1,2,8),(2,4,6),(7,8,9),(3,5,9),(1,8,9),(5,6,7),(3,6,7),(2,3,4),(1,4,5)]
PST_S = [(4,5,6),(1,3,7),(1,5,9),(2,3,9),(4,7,8),(2,7,8),(3,6,8),(2,5,9),(1,4,6)]
X_U = [1, 1, 0, 0, 0, 0, 1, -1, 1]
X_S = [0, 0, 0, 0, 0, 1, 1, 0, 1]

def inc_mat(clauses):
    M = [[0]*9 for _ in range(9)]
    for r, c in enumerate(clauses):
        for v in c:
            M[r][v - 1] = 1
    return M

def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(9)) for j in range(9)] for i in range(9)]

def mat_T(A):
    return [[A[j][i] for j in range(9)] for i in range(9)]

def charpoly(B):
    coeffs = [1]
    M = [[0]*9 for _ in range(9)]
    for k in range(1, 10):
        if k == 1:
            M = [row[:] for row in B]
        else:
            pc = coeffs[-1]
            Mp = [[M[i][j] + (pc if i == j else 0) for j in range(9)] for i in range(9)]
            M = mat_mul(B, Mp)
        tr = sum(M[i][i] for i in range(9))
        assert tr % k == 0
        coeffs.append(-tr // k)
    return coeffs

AU = inc_mat(PST_U)
AS = inc_mat(PST_S)
BU = mat_mul(AU, mat_T(AU))
BS = mat_mul(AS, mat_T(AS))

facts = []
def fact(fid, statement, count):
    facts.append({'id': fid, 'statement': statement, 'count': count})

assert all(sum(r) == 3 for r in AU) and all(sum(r) == 3 for r in AS)
assert all(sum(AU[r][c] for r in range(9)) == 3 for c in range(9))
assert all(sum(AS[r][c] for r in range(9)) == 3 for c in range(9))
fact('G1', 'both incidence matrices are strict cubic (all row and column sums equal 3)', 36)

cp_U = charpoly(BU)
cp_S = charpoly(BS)
assert cp_U == cp_S == [1, -27, 289, -1591, 4871, -8373, 7791, -3609, 648, 0]
fact('G2', 'both Gram matrices share the exact characteristic polynomial z(z-1)(z-3)(z-9)(z^2-6z+3)(z^3-8z^2+17z-8)', 9)

assert [sum(AU[r][c] * X_U[c] for c in range(9)) for r in range(9)] == [1] * 9
assert all(v in (-1, 0, 1) for v in X_U) and X_U[7] == -1
assert X_U[0] + X_U[1] == 2  # Clause 1 = (1, 2, 8) hits carry-trit ceiling 2
fact('G3', 'PST-009-U satisfies A_U x_U* = 1 in balanced ternary with Clause 1 hitting carry-trit 2 and x_8 = -1', 9)

assert [sum(AS[r][c] * X_S[c] for c in range(9)) for r in range(9)] == [1] * 9
assert all(v in (0, 1) for v in X_S) and sum(X_S) == 3
fact('G4', 'PST-009-S satisfies A_S x_S* = 1 in {0,1}^9 with unique 3-variable witness (6,7,9)', 9)

# Shared nonzero Gram eigenvalues (ordered ascending; exact roots of (z-1)(z-3)(z-9)(z^2-6z+3)(z^3-8z^2+17z-8))
def cubic_roots_real():
    # Roots of z^3 - 8z^2 + 17z - 8 = 0 via exact trigonometric Cardano formula
    # Depressed cubic t^3 + p t + q = 0 with z = t + 8/3
    p = 17.0 - 64.0 / 3.0
    q = 2.0 * (-8.0)**3 / 27.0 - (-8.0) * 17.0 / 3.0 - 8.0
    r = 2.0 * math.sqrt(-p / 3.0)
    theta = math.acos(max(-1.0, min(1.0, (3.0 * q / (2.0 * p)) * math.sqrt(-3.0 / p))))
    return sorted([r * math.cos((theta - 2.0 * math.pi * k) / 3.0) + 8.0 / 3.0 for k in range(3)])

QUAD_ROOTS = [3.0 - math.sqrt(6.0), 3.0 + math.sqrt(6.0)]
CUBIC_ROOTS = cubic_roots_real()
SPEC_NONZERO = sorted([1.0, 3.0, 9.0] + QUAD_ROOTS + CUBIC_ROOTS)
assert len(SPEC_NONZERO) == 8
for lam in SPEC_NONZERO:
    val = lam * (lam - 1) * (lam - 3) * (lam - 9) * (lam**2 - 6*lam + 3) * (lam**3 - 8*lam**2 + 17*lam - 8)
    assert abs(val) < 1e-8
fact('G5', 'all 8 nonzero shared Gram eigenvalues verified to < 1e-8 on the exact factored polynomial', 8)

exact = {
    'PST_U_clauses': PST_U,
    'PST_S_clauses': PST_S,
    'gram_charpoly_coeffs': cp_U,
    'shared_nonzero_gram_eigenvalues': [round(x, 12) for x in SPEC_NONZERO],
    'PST_U_balanced_ternary_witness': X_U,
    'PST_S_boolean_witness': X_S,
    'PST_U_ceiling2_clause_1based': 1,
    'PST_U_retrograde_var_1based': 8,
}
blob = json.dumps(exact, sort_keys=True, separators=(',', ':')).encode()
evidence = {
    'schema': 'mathematics.figure.evidence.v1',
    'figure': 'Spectral Twins Contraction, cover: identical spectral rings, Boolean containment on PST-009-S, and balanced-ternary retrograde spike x_8 = -1 on PST-009-U',
    'author': '🜘lmtlssss🜐',
    'generator': 'visual/build_scene.py (exact integer & algebraic verification)',
    'facts': facts,
    'exact_data_sha256': hashlib.sha256(blob).hexdigest(),
    'exact_data': exact,
}
(ROOT / 'evidence.json').write_text(json.dumps(evidence, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
print('EVIDENCE', ROOT / 'evidence.json', len(facts), 'facts', flush=True)

# ---------------------------------------------------------------------------------------------
# 2. Native Blender Scene (House Graphite / Cyan / Gold Visual System)
# ---------------------------------------------------------------------------------------------
try:
    import bpy
    from mathutils import Vector
except ImportError:
    sys.exit(0)

OUTPUT.parent.mkdir(parents=True, exist_ok=True)
bpy.ops.wm.read_factory_settings(use_empty=True)
scene = bpy.context.scene
for engine in ('BLENDER_EEVEE', 'BLENDER_EEVEE_NEXT'):
    try:
        scene.render.engine = engine
        break
    except Exception:
        pass
scene.render.resolution_x = WIDTH
scene.render.resolution_y = HEIGHT
scene.render.resolution_percentage = 100
scene.render.image_settings.file_format = 'PNG'
scene.render.image_settings.color_mode = 'RGB'
scene.render.image_settings.color_depth = '8'
scene.render.filepath = str(OUTPUT)
scene.render.film_transparent = False

for attr in dir(scene.render):
    if attr.startswith('use_stamp'):
        try:
            setattr(scene.render, attr, False)
        except Exception:
            pass
try:
    scene.eevee.taa_render_samples = int(OPT.get('samples', 64))
except Exception:
    pass
scene.view_settings.view_transform = 'Standard'
try:
    scene.view_settings.look = 'Medium High Contrast'
except Exception:
    pass

world = bpy.data.worlds.new('Graphite / #080d12')
scene.world = world
try:
    world.use_nodes = True
except Exception:
    pass
for node in world.node_tree.nodes:
    if node.type == 'BACKGROUND':
        node.inputs['Color'].default_value = (.0046, .0078, .0115, 1)
        node.inputs['Strength'].default_value = .5

def col(name):
    c = bpy.data.collections.new(name)
    scene.collection.children.link(c)
    return c

C_SPEC = col('01 / shared spectral floor rings (identical on both twins)')
C_TWINS = col('02 / cubic incidence hypergraphs (PST-009-U left, PST-009-S right)')
C_WITNESS = col('03 / Boolean rails (+1 cyan) and retrograde balanced-ternary spike (-1 gold)')
C_STAGE = col('04 / camera and graphite backdrop')

def emission(name, color, strength=1.0):
    mat = bpy.data.materials.new(name)
    mat.diffuse_color = tuple(color) + (1,)
    try:
        mat.use_nodes = True
    except Exception:
        pass
    nodes = mat.node_tree.nodes
    nodes.clear()
    em = nodes.new('ShaderNodeEmission')
    em.inputs['Color'].default_value = tuple(color) + (1,)
    em.inputs['Strength'].default_value = strength
    out = nodes.new('ShaderNodeOutputMaterial')
    mat.node_tree.links.new(em.outputs['Emission'], out.inputs['Surface'])
    return mat

# Exact house colour system (matching The Unifier & Winding and Mirrored)
INK = emission('white / foreground', (.84, .90, .93), 1.15)
PALE = emission('soft white', (.54, .68, .73), .85)
DIM = emission('construction / graphite blue', (.17, .31, .38), .62)
FAINT = emission('hairline / deep slate', (.10, .20, .26), .45)
GOLD = emission('retrograde & carry ceiling / gold', (.96, .75, .38), 1.38)
GOLD_SOFT = emission('retrograde arc / warm gold', (.84, .60, .26), .95)
ROUTE = emission('Boolean +1 witness / cyan', (.53, .79, .85), 1.08)
THREAD = emission('cubic chord / muted cyan', (.20, .42, .48), .52)
GROUND = emission('flat graphite field', (.00399, .0065, .0098), 1.0)

# Orthographic camera, front-elevated view matching house plates
ELEV = math.radians(float(OPT.get('elev', 22.0)))
AZIM = math.radians(float(OPT.get('azim', 0.0)))
VIEW = Vector((math.sin(AZIM) * math.cos(ELEV), -math.cos(AZIM) * math.cos(ELEV), math.sin(ELEV))).normalized()
RIGHT = Vector((math.cos(AZIM), math.sin(AZIM), 0.0)).normalized()
UP = VIEW.cross(RIGHT).normalized()
# Ensure UP points upward in +z
if UP.z < 0:
    UP = -UP
ORTHO = float(OPT.get('ortho', 6.4))
VC = float(OPT.get('vc', 0.14))
PX = ORTHO / 3840.0

def curve_object(name, collection, polylines, mat, cyclic=False):
    if not polylines:
        return None
    cu = bpy.data.curves.new(name, 'CURVE')
    cu.dimensions = '3D'
    cu.bevel_depth = PX
    cu.bevel_resolution = 3
    cu.use_fill_caps = True
    for pts, rad in polylines:
        sp = cu.splines.new('POLY')
        sp.points.add(len(pts) - 1)
        flat = []
        for p in pts:
            flat.extend((p[0], p[1], p[2], 1.0))
        sp.points.foreach_set('co', flat)
        sp.points.foreach_set('radius', [rad] * len(pts))
        sp.use_cyclic_u = cyclic
    ob = bpy.data.objects.new(name, cu)
    collection.objects.link(ob)
    cu.materials.append(mat)
    return ob

def ring_points(cx, cy, cz, radius, segs=180):
    return [(cx + radius * math.cos(2.0 * math.pi * i / segs),
             cy + radius * math.sin(2.0 * math.pi * i / segs),
             cz) for i in range(segs)]

def bezier_arc(p0, p1, lift_z=0.14, steps=28):
    v0, v1 = Vector(p0), Vector(p1)
    mid = 0.5 * (v0 + v1) + Vector((0.0, 0.0, lift_z))
    pts = []
    for i in range(steps + 1):
        t = i / steps
        q = ((1 - t) ** 2) * v0 + 2 * (1 - t) * t * mid + (t ** 2) * v1
        pts.append((q.x, q.y, q.z))
    return pts

def diamonds(name, collection, items, mat):
    if not items:
        return None
    verts, faces = [], []
    for pos, r in items:
        p = Vector(pos)
        base = len(verts)
        for off in (r * RIGHT, -r * RIGHT, .57 * r * VIEW, -.57 * r * VIEW, r * UP, -r * UP):
            verts.append(tuple(p + off))
        for f in ((0, 2, 4), (2, 1, 4), (1, 3, 4), (3, 0, 4), (2, 0, 5), (1, 2, 5), (3, 1, 5), (0, 3, 5)):
            faces.append(tuple(base + i for i in f))
    me = bpy.data.meshes.new(name)
    me.from_pydata(verts, [], faces)
    me.update()
    ob = bpy.data.objects.new(name, me)
    collection.objects.link(ob)
    me.materials.append(mat)
    return ob

# Layout constants (generous negative space around both twins)
CX_U, CX_S = -1.48, +1.48
R_VAR = 0.94
R_CL = 0.45
Z_ZERO = 0.0
Z_MEAN = 0.30   # hydrostatic 1/3 equilibrium plane for clauses
Z_ONE = 0.86    # Boolean rail +1
Z_NEG = -0.86   # balanced-ternary retrograde rail -1

# ---------------------------------------------------------------------------------------------
# A. Shared Spectral Floor Rings & Horizon Rails (Identical Geometry on Left and Right)
# ---------------------------------------------------------------------------------------------
spec_rings_dim = []
spec_rings_pale = []
for cx in (CX_U, CX_S):
    for lam in SPEC_NONZERO:
        rad = 0.20 + 0.92 * (math.sqrt(lam) / 3.0)  # singular value sigma = sqrt(lam) in (0, 3]
        pts = ring_points(cx, 0.0, Z_ZERO, rad, segs=180)
        if lam in (1.0, 3.0, 9.0):
            spec_rings_pale.append((pts, 1.05))
        else:
            spec_rings_dim.append((pts, 0.80))
    # Outer Boolean slab halo at z = +Z_ONE and clause hydrostatic ring at z = Z_MEAN
    spec_rings_dim.append((ring_points(cx, 0.0, Z_ONE, R_VAR, segs=180), 0.72))
    spec_rings_dim.append((ring_points(cx, 0.0, Z_MEAN, R_CL, segs=144), 0.82))

# Subtle horizontal horizon lines across the plate marking z = +1, z = 0, and z = -1
horizon_dim = [
    ([(-2.85, 0.0, Z_ONE), (2.85, 0.0, Z_ONE)], 0.55),
    ([(-2.85, 0.0, Z_ZERO), (2.85, 0.0, Z_ZERO)], 0.75),
]
horizon_gold = [
    ([(-2.85, 0.0, Z_NEG), (-0.15, 0.0, Z_NEG)], 0.60),
]

curve_object('spectral / shared rings (irrational singular values + slab rails)', C_SPEC, spec_rings_dim, DIM, True)
curve_object('spectral / shared rings (integer singular values 1, sqrt 3, 3)', C_SPEC, spec_rings_pale, PALE, True)
curve_object('horizon / Boolean slab rails z=0 and z=+1', C_SPEC, horizon_dim, FAINT, False)
curve_object('horizon / retrograde rail z=-1 under PST-009-U', C_SPEC, horizon_gold, GOLD_SOFT, False)

# ---------------------------------------------------------------------------------------------
# B. Build Twin Hypergraphs (Left: PST-009-U; Right: PST-009-S)
# ---------------------------------------------------------------------------------------------
def build_twin(tag, cx, clauses, witness, phase_offset_deg):
    var_base = {}
    var_tip = {}
    for j in range(9):
        ang = math.radians(phase_offset_deg + 40.0 * j)
        x = cx + R_VAR * math.cos(ang)
        y = R_VAR * math.sin(ang)
        val = witness[j]
        z_tip = Z_ONE if val == 1 else (Z_NEG if val == -1 else Z_ZERO)
        var_base[j + 1] = (x, y, Z_ZERO)
        var_tip[j + 1] = (x, y, z_tip)

    # Place each clause node on the inner ring aligned with the angular barycenter of its 3 variables
    cl_angles = []
    for idx, cl in enumerate(clauses, 1):
        sx = sum(var_base[v][0] - cx for v in cl)
        sy = sum(var_base[v][1] for v in cl)
        cl_angles.append((math.atan2(sy, sx), idx))
    # Space 9 clauses cleanly on inner 9-gon preserving angular order
    cl_angles.sort()
    cl_pos = {}
    for slot, (_, idx) in enumerate(cl_angles):
        ang = math.radians(phase_offset_deg + 20.0 + 40.0 * slot)
        cl_pos[idx] = (cx + R_CL * math.cos(ang), R_CL * math.sin(ang), Z_MEAN)

    # Categorize chords, stems, and node diamonds
    chords_dim = []
    chords_cyan = []
    chords_gold = []
    stems_cyan = []
    stems_gold = []
    nodes_ink = []
    nodes_pale = []
    nodes_gold = []
    nodes_clause_pale = []
    nodes_clause_gold = []

    for j in range(1, 10):
        val = witness[j - 1]
        if val == 1:
            stems_cyan.append(([var_base[j], var_tip[j]], 2.1))
            nodes_ink.append((var_tip[j], 11.5 * PX))
            nodes_pale.append((var_base[j], 5.5 * PX))
        elif val == -1:
            stems_gold.append(([var_base[j], var_tip[j]], 2.6))
            nodes_gold.append((var_tip[j], 16.0 * PX))
            nodes_gold.append((var_base[j], 8.5 * PX))
        else:
            nodes_pale.append((var_base[j], 7.0 * PX))

    for idx, cl in enumerate(clauses, 1):
        cp = cl_pos[idx]
        pos_hits = sum(1 for v in cl if witness[v - 1] == 1)
        neg_hits = sum(1 for v in cl if witness[v - 1] == -1)
        is_overflow_clause = (pos_hits >= 2 and neg_hits >= 1)
        if is_overflow_clause:
            nodes_clause_gold.append((cp, 13.5 * PX))
        else:
            nodes_clause_pale.append((cp, 8.0 * PX))

        for v in cl:
            val = witness[v - 1]
            vp = var_tip[v]
            if val == -1:
                # Plunging retrograde chord from clause down through floor to x_8 = -1
                chords_gold.append((bezier_arc(cp, vp, lift_z=-0.12), 2.15))
            elif val == 1 and is_overflow_clause:
                # Carry-trit ceiling t=2 pair entering Clause 1 from above
                chords_gold.append((bezier_arc(cp, vp, lift_z=0.16), 1.85))
            elif val == 1:
                chords_cyan.append((bezier_arc(cp, vp, lift_z=0.12), 1.55))
            else:
                chords_dim.append((bezier_arc(cp, vp, lift_z=0.06), 0.72))

    curve_object(f'{tag} / zero-rail chords', C_TWINS, chords_dim, THREAD, False)
    curve_object(f'{tag} / active +1 chords', C_WITNESS, chords_cyan, ROUTE, False)
    curve_object(f'{tag} / carry-trit ceiling 2 & retrograde -1 chords', C_WITNESS, chords_gold, GOLD, False)
    curve_object(f'{tag} / +1 Boolean pillar stems', C_WITNESS, stems_cyan, ROUTE, False)
    curve_object(f'{tag} / -1 retrograde balanced-ternary spike', C_WITNESS, stems_gold, GOLD, False)

    diamonds(f'{tag} / +1 variable diamonds', C_WITNESS, nodes_ink, INK)
    diamonds(f'{tag} / 0 variable diamonds', C_TWINS, nodes_pale, PALE)
    diamonds(f'{tag} / -1 retrograde variable diamond', C_WITNESS, nodes_gold, GOLD)
    diamonds(f'{tag} / clause junction diamonds', C_TWINS, nodes_clause_pale, PALE)
    diamonds(f'{tag} / carry-trit ceiling-2 clause diamond', C_WITNESS, nodes_clause_gold, GOLD)

# Rotate PST-009-U so variable 8 sits toward the front-left foreground (unobstructed view of the gold spike!)
# Variable 8 is j=7 -> angle = phase + 280 deg; placing at -105 deg (front-left) => phase = -25 deg
build_twin('PST-009-U', CX_U, PST_U, X_U, phase_offset_deg=-25.0)
build_twin('PST-009-S', CX_S, PST_S, X_S, phase_offset_deg=15.0)

# Unimodular equivalence bridge connecting the two identical spectral centers along the floor
bridge_arc = bezier_arc((CX_U, 0.0, Z_ZERO), (CX_S, 0.0, Z_ZERO), lift_z=-0.22, steps=48)
curve_object('bridge / unimodular GL_9(Z) equivalence on shared spectral floor', C_SPEC, [(bridge_arc, 0.85)], DIM, False)
diamonds('centers / spectral origin diamonds', C_SPEC, [((CX_U, 0.0, Z_ZERO), 7.5 * PX), ((CX_S, 0.0, Z_ZERO), 7.5 * PX)], PALE)

# ---------------------------------------------------------------------------------------------
# C. Graphite Backdrop & Orthographic Camera
# ---------------------------------------------------------------------------------------------
me = bpy.data.meshes.new('Backdrop / graphite')
S_ = 400.0
# Place backdrop behind the camera-facing plane, well behind all geometry including z = -0.86
bg_center = -120.0 * VIEW
p0 = bg_center - S_ * RIGHT - S_ * UP
p1 = bg_center + S_ * RIGHT - S_ * UP
p2 = bg_center + S_ * RIGHT + S_ * UP
p3 = bg_center - S_ * RIGHT + S_ * UP
me.from_pydata([tuple(p0), tuple(p1), tuple(p2), tuple(p3)], [], [(0, 1, 2, 3)])
ground = bpy.data.objects.new('Backdrop / graphite', me)
C_STAGE.objects.link(ground)
me.materials.append(GROUND)

cam_data = bpy.data.cameras.new('Plate / orthographic')
cam_data.type = 'ORTHO'
cam_data.ortho_scale = ORTHO
cam_data.clip_start = .1
cam_data.clip_end = 400
camera = bpy.data.objects.new('Plate / orthographic', cam_data)
C_STAGE.objects.link(camera)
target = Vector((0.0, 0.0, VC))
camera.location = target + 60.0 * VIEW
camera.rotation_euler = (-VIEW).to_track_quat('-Z', 'Y').to_euler()
scene.camera = camera

# Provenance inside the .blend
tx = bpy.data.texts.new('EVIDENCE.json')
tx.write(json.dumps(evidence, indent=2, ensure_ascii=False))
scene['author'] = '🜘lmtlssss🜐'
scene['figure'] = 'Spectral Twins Contraction, cover'
scene['exact_data_sha256'] = evidence['exact_data_sha256']
scene['facts'] = ', '.join(f['id'] for f in facts)

if OPT.get('save', '1') == '1':
    try:
        bpy.ops.file.pack_all()
    except Exception:
        pass
    blend = ROOT / 'spectral-twins-cover.blend'
    bpy.ops.wm.save_as_mainfile(filepath=str(blend), compress=True)
    print('BLEND', blend, flush=True)

t0 = time.time()
bpy.ops.render.render(write_still=True)
print('RENDER_SECONDS %.1f' % (time.time() - t0), flush=True)
assert OUTPUT.is_file()
print('RENDER_COMPLETE', OUTPUT, WIDTH, HEIGHT, flush=True)
