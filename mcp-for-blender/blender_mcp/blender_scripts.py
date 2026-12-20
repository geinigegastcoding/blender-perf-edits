"""Scripts the server runs inside Blender through the addon's execute_code command.

Building observation tools out of execute_code instead of new addon commands
means they work with every addon already installed; only this package has to
update. Each script reads its arguments from an `ARGS` dict and prints one
RESULT_MARKER line carrying its JSON result, which `parse_result` picks out of
whatever else the script printed.
"""

import json

RESULT_MARKER = "__MCP_RESULT__"


def build(script: str, args: dict) -> str:
    """Wrap a script body in a function, so it can `return` its result early.

    The addon catches Exception around execute_code, but not SystemExit, so an
    early exit must never be spelled as one.
    """
    body = "\n".join("    " + line if line.strip() else "" for line in script.strip("\n").splitlines())
    # json.loads of a Python string literal, since JSON's true/null aren't Python.
    return (
        "import json as _json\n"
        f"ARGS = _json.loads({json.dumps(json.dumps(args, separators=(',', ':')))})\n"
        f"def _main():\n{body}\n"
        f"print({RESULT_MARKER!r} + _json.dumps(_main(), separators=(',', ':')))\n"
    )


def parse_result(output: str) -> dict:
    for line in reversed((output or "").splitlines()):
        if line.startswith(RESULT_MARKER):
            return json.loads(line[len(RESULT_MARKER):])
    raise ValueError("Blender script finished without a result")


# One line per object, carrying only the fields the caller asked for, so the
# default listing stays a few tokens per object. Dimensions come from the
# evaluated world bounding box, which is what matters for placement (modifiers
# and parent scale included), and are only computed when asked for.
# In the order they appear on a line.
SCENE_FIELDS = ("location", "rotation", "scale", "size", "ground", "parent", "details", "materials",
                "modifiers", "animation", "hidden", "children", "topology", "weights", "settings")
SCENE_DEFAULT_FIELDS = ("location", "size", "children", "hidden")

SCENE_SUMMARY = r'''
import bpy, math
from mathutils import Vector

scene = bpy.context.scene
F = set(ARGS.get("fields") or ())
depsgraph = bpy.context.evaluated_depsgraph_get() if F & {"size", "ground"} else None
limit = max(1, min(int(ARGS.get("limit") or 20), 500))
query = (ARGS.get("query") or "").strip().lower()
root_name = ARGS.get("root")

def r(v):
    return round(float(v), 2)

def bounds(obj):
    if obj.type in {"EMPTY", "LIGHT", "CAMERA"}:
        return None
    try:
        ev = obj.evaluated_get(depsgraph)
        _pts = [ev.matrix_world @ Vector(c) for c in ev.bound_box]
        return [min(p[0] for p in _pts), min(p[1] for p in _pts), min(p[2] for p in _pts)], [max(p[0] for p in _pts), max(p[1] for p in _pts), max(p[2] for p in _pts)]
    except Exception:
        return None

def line(obj, depth=0):
    parts = [("  " * depth) + obj.name, obj.type.lower()]
    mw = obj.matrix_world if F & {"location", "rotation", "scale"} else None
    if "location" in F:
        loc = mw.translation
        parts.append(f"at ({r(loc.x)}, {r(loc.y)}, {r(loc.z)})")
    if "rotation" in F:
        e = mw.to_euler()
        parts.append(f"rot ({round(math.degrees(e.x))}, {round(math.degrees(e.y))}, {round(math.degrees(e.z))})")
    if "scale" in F:
        s = mw.to_scale()
        parts.append(f"scale ({r(s.x)}, {r(s.y)}, {r(s.z)})")
    b = bounds(obj) if F & {"size", "ground"} else None
    if b and "size" in F:
        parts.append(f"size {r(b[1][0] - b[0][0])}x{r(b[1][1] - b[0][1])}x{r(b[1][2] - b[0][2])}")
    if b and "ground" in F:
        if abs(b[0][2]) < 0.005:
            parts.append("on ground")
        elif b[0][2] < -0.005:
            parts.append(f"below ground by {r(-b[0][2])}")
        else:
            parts.append(f"floating {r(b[0][2])}")
    if "parent" in F and obj.parent:
        parts.append(f"parent {obj.parent.name}")
    if "details" in F:
        if obj.type == "MESH":
            parts.append(f"{len(obj.data.polygons)} faces")
        elif obj.type == "ARMATURE":
            parts.append(f"{len(obj.data.bones)} bones")
        elif obj.type == "LIGHT":
            parts.append(f"{obj.data.type.lower()} {r(obj.data.energy)}W")
    if "materials" in F:
        mats = [s.material.name for s in getattr(obj, "material_slots", []) if s.material]
        if mats:
            parts.append("mat " + ", ".join(mats[:3]) + ("..." if len(mats) > 3 else ""))
    if "modifiers" in F and obj.modifiers:
        parts.append("mods " + ", ".join(m.type.lower() for m in obj.modifiers))
    if "animation" in F and obj.animation_data and obj.animation_data.action:
        parts.append(f"anim {obj.animation_data.action.name}")
    if "hidden" in F and (obj.hide_get() or obj.hide_render):
        parts.append("hidden")
    if "children" in F and obj.children:
        parts.append(f"{len(obj.children)} children")
    if "topology" in F and obj.type == "MESH":
        parts.append(topology(obj))
    if "weights" in F and obj.type == "MESH":
        w = weights(obj)
        if w:
            parts.append(w)
    return " | ".join(parts)

def topology(obj):
    if obj.mode == "EDIT":
        obj.update_from_editmode()
    me = obj.data
    try:
        import numpy as np
        nv, ne, np_, nl = len(me.vertices), len(me.edges), len(me.polygons), len(me.loops)
        if np_:
            lt = np.empty(np_, dtype=np.int32)
            me.polygons.foreach_get("loop_total", lt)
            quads = int(np.count_nonzero(lt == 4))
            tris = int(np.count_nonzero(lt == 3))
            ngons = int(np.count_nonzero(lt > 4))
        else:
            quads = tris = ngons = 0
        if ne:
            attrs = getattr(me, "attributes", None)
            if nl:
                le = np.empty(nl, dtype=np.int32)
                ce_attr = attrs.get(".corner_edge") if attrs is not None else None
                if ce_attr is not None:
                    ce_attr.data.foreach_get("value", le)
                else:
                    me.loops.foreach_get("edge_index", le)
                efc = np.bincount(le, minlength=ne)
            else:
                efc = np.zeros(ne, dtype=np.intp)
            bd_mask = efc == 1
            boundary = int(np.count_nonzero(bd_mask))
            non_manifold = int(np.count_nonzero((efc != 2) & ~bd_mask))
            ev = np.empty(ne * 2, dtype=np.int32)
            ev_attr = attrs.get(".edge_verts") if attrs is not None else None
            if ev_attr is not None:
                ev_attr.data.foreach_get("value", ev)
            else:
                me.edges.foreach_get("vertices", ev)
            v_deg = np.bincount(ev, minlength=nv)
            loose = int(np.count_nonzero(v_deg == 0))
            v_has_bd = np.zeros(nv, dtype=bool)
            if boundary:
                v_has_bd[ev.reshape(-1, 2)[bd_mask].ravel()] = True
            poles = int(np.count_nonzero((v_deg != 0) & (v_deg != 2) & (v_deg != 4) & ~v_has_bd))
        else:
            non_manifold = boundary = poles = 0
            loose = nv
        return (f"{quads} quads, {tris} tris, {ngons} ngons; "
                f"{non_manifold} non-manifold, {boundary} boundary edges, {loose} loose verts, {poles} poles")
    except Exception:
        import bmesh
        bm = bmesh.new()
        try:
            bm.from_mesh(me)
            sides = [len(f.verts) for f in bm.faces]
            non_manifold = sum(1 for e in bm.edges if not e.is_manifold and not e.is_boundary)
            boundary = sum(1 for e in bm.edges if e.is_boundary)
            loose = sum(1 for v in bm.verts if not v.link_edges)
            poles = sum(1 for v in bm.verts if len(v.link_edges) not in (0, 2, 4) and not v.is_boundary)
        finally:
            bm.free()
        return (f"{sides.count(4)} quads, {sides.count(3)} tris, {sum(1 for n in sides if n > 4)} ngons; "
                f"{non_manifold} non-manifold, {boundary} boundary edges, {loose} loose verts, {poles} poles")

def weights(obj):
    arm = next((m.object for m in obj.modifiers if m.type == "ARMATURE" and m.object), None)
    if arm is None:
        return None
    deform = {b.name for b in arm.data.bones if b.use_deform}
    vgs = obj.vertex_groups
    vg_names = set()
    groups = set()
    for g in vgs:
        name = g.name
        vg_names.add(name)
        if name in deform:
            groups.add(g.index)
    verts = obj.data.vertices
    n_verts = len(verts)
    if not groups:
        unweighted = n_verts
    else:
        in_groups = groups.__contains__
        unweighted = 0
        try:
            import bmesh
            bm_w = bmesh.new()
            try:
                bm_w.from_mesh(obj.data)
                dl = bm_w.verts.layers.deform.active
                if dl is None:
                    unweighted = n_verts
                elif len(groups) == len(vgs):
                    # Blender clamps vertex weights to [0, 1], so truthy weight <=> weight > 0
                    unweighted = sum(1 for v in bm_w.verts if not v[dl] or not any(v[dl].values()))
                else:
                    for v in bm_w.verts:
                        d = v[dl]
                        if not d:
                            unweighted += 1
                            continue
                        for gi, w in d.items():
                            if w > 0.0 and in_groups(gi):
                                break
                        else:
                            unweighted += 1
            finally:
                bm_w.free()
        except Exception:
            unweighted = 0
            for v in verts:
                for g in v.groups:
                    if g.weight > 0.0 and in_groups(g.group):
                        break
                else:
                    unweighted += 1
    missing = sorted(deform - vg_names)
    return (f"{unweighted} of {n_verts} verts unweighted by {arm.name}"
            + (f"; deform bones with no group: {', '.join(missing[:10])}" + ("..." if len(missing) > 10 else "") if missing else ""))

lines = []
total = 0
if root_name:
    root = bpy.data.objects.get(root_name)
    if root is None:
        return {"error": f"No object named {root_name!r}"}
    def walk(obj, depth):
        nonlocal total
        total += 1
        if len(lines) < limit:
            lines.append(line(obj, depth))
        for child in obj.children:
            walk(child, depth + 1)
    walk(root, 0)
else:
    if query:
        objs = [o for o in scene.objects if query in o.name.lower()]
    else:
        objs = [o for o in scene.objects if o.parent is None]
    total = len(objs)
    lines = [line(o) for o in objs[:limit]]

counts = {}
for o in scene.objects:
    counts[o.type.lower()] = counts.get(o.type.lower(), 0) + 1

active = bpy.context.view_layer.objects.active
selected = [o.name for o in bpy.context.selected_objects]
header = {
    "scene": scene.name,
    "object_counts": counts,
    "selected": selected[:5],
    "selected_count": len(selected),
    "active": active.name if active else None,
    "mode": bpy.context.mode,
}
if "settings" in F:
    world = scene.world
    hdri = None
    if world and world.use_nodes:
        for n in world.node_tree.nodes:
            if n.type == "TEX_ENVIRONMENT" and n.image:
                hdri = n.image.name
    header["settings"] = {
        "file": bpy.data.filepath or "(unsaved)",
        "engine": scene.render.engine,
        "frames": [scene.frame_start, scene.frame_end, scene.frame_current],
        "fps": scene.render.fps,
        "resolution": [scene.render.resolution_x, scene.render.resolution_y],
        "camera": scene.camera.name if scene.camera else None,
        "world_hdri": hdri,
        "unit_scale": scene.unit_settings.scale_length,
    }
return {"header": header, "lines": lines, "total": total, "shown": len(lines)}
'''


# Renders the 3D viewport offscreen with chosen camera matrices and shading,
# tiles the results into one PNG, and restores every setting it touched. The
# offscreen path matches the addon's own screenshot, which works while the
# Blender window is in the background.
LOOK = r'''
import bpy, math, os
import gpu
import numpy as np
from mathutils import Vector, Matrix

scene = bpy.context.scene
depsgraph = bpy.context.evaluated_depsgraph_get()
mode = ARGS["mode"]
max_size = int(ARGS.get("max_size") or 768)

if mode == "image":
    # An image in the file ("Render Result", a texture) or on disk. Float images and
    # render results go through save_render so the scene's view transform applies,
    # as it would to the final render; byte images are shown as they are.
    import os
    ref = ARGS.get("image") or ""
    src = bpy.data.images.get(ref)
    temp = []  # images this look created, removed at the end
    if src is None:
        path = bpy.path.abspath(ref)
        if not os.path.isfile(path):
            return {"error": f"No image named {ref!r} in the file and no file at {path!r}"}
        try:
            src = bpy.data.images.load(path, check_existing=False)
        except Exception as e:
            return {"error": f"Couldn't load {path!r} as an image: {e}"}
        temp.append(src)
    out = ARGS["filepath"]
    settings = scene.render.image_settings
    saved_settings = [(a, getattr(settings, a)) for a in ("file_format", "color_mode", "color_depth")]
    try:
        if src.type == "RENDER_RESULT" or src.is_float:
            settings.file_format = "PNG"
            settings.color_mode = "RGBA"
            settings.color_depth = "8"
            try:
                src.save_render(out, scene=scene)
            except Exception as e:
                return {"error": f"Couldn't read {src.name!r}" + (" (nothing rendered yet?)" if src.type == "RENDER_RESULT" else "") + f": {e}"}
            img = bpy.data.images.load(out, check_existing=False)
            temp.append(img)
        elif src in temp:
            img = src
        else:
            img = src.copy()  # never resize the user's own image
            temp.append(img)
        w0, h0 = img.size
        if not w0 or not h0:
            return {"error": f"{src.name!r} has no pixels"}
        s = min(1.0, max_size / max(w0, h0))
        if s < 1.0:
            img.scale(max(1, int(w0 * s)), max(1, int(h0 * s)))
        img.filepath_raw = out
        img.file_format = "PNG"
        img.save()
        w, h = img.size
    finally:
        for attr, value in saved_settings:
            try:
                setattr(settings, attr, value)
            except Exception:
                pass
        for im in temp:
            try:
                bpy.data.images.remove(im)
            except Exception:
                pass
    return {"mode": "image", "image": ref, "original_size": [w0, h0], "width": w, "height": h}

area = space = region = None
for a in bpy.context.screen.areas:
    if a.type == "VIEW_3D":
        area, space = a, a.spaces.active
        region = next((rg for rg in a.regions if rg.type == "WINDOW"), None)
        break
if region is None:
    return {"error": "No 3D viewport is open in Blender"}

names = ARGS.get("target") or []
if names:
    missing = [n for n in names if n not in bpy.data.objects]
    if missing:
        return {"error": "No object named " + ", ".join(repr(m) for m in missing)}
    targets = []
    def add(o):
        if o not in targets:
            targets.append(o)
            for c in o.children:
                add(c)
    for n in names:
        add(bpy.data.objects[n])
else:
    targets = [o for o in scene.objects if o.visible_get() and o.type not in {"CAMERA", "LIGHT"}]

def world_bounds(objs):
    lo0 = lo1 = lo2 = float("inf")
    hi0 = hi1 = hi2 = float("-inf")
    found = False
    for o in objs:
        if o.type == "EMPTY" and not o.children:
            p = o.matrix_world.translation
            x, y, z = p.x, p.y, p.z
            if x < lo0: lo0 = x
            if y < lo1: lo1 = y
            if z < lo2: lo2 = z
            if x > hi0: hi0 = x
            if y > hi1: hi1 = y
            if z > hi2: hi2 = z
            found = True
            continue
        try:
            ev = o.evaluated_get(depsgraph)
            _pts = [ev.matrix_world @ Vector(c) for c in ev.bound_box]
            for p in _pts:
                if p[0] < lo0: lo0 = p[0]
                if p[1] < lo1: lo1 = p[1]
                if p[2] < lo2: lo2 = p[2]
                if p[0] > hi0: hi0 = p[0]
                if p[1] > hi1: hi1 = p[1]
                if p[2] > hi2: hi2 = p[2]
            found = True
        except Exception:
            p = o.matrix_world.translation
            x, y, z = p.x, p.y, p.z
            if x < lo0: lo0 = x
            if y < lo1: lo1 = y
            if z < lo2: lo2 = z
            if x > hi0: hi0 = x
            if y > hi1: hi1 = y
            if z > hi2: hi2 = z
            found = True
    if not found:
        return Vector((0, 0, 0)), Vector((0, 0, 0))
    return Vector((lo0, lo1, lo2)), Vector((hi0, hi1, hi2))

lo, hi = world_bounds(targets)
center = (lo + hi) / 2
radius = max((hi - lo).length / 2, 0.05)

FOV = math.radians(35)

def perspective(aspect, near, far):
    f = 1 / math.tan(FOV / 2)
    return Matrix((
        (f / aspect, 0, 0, 0),
        (0, f, 0, 0),
        (0, 0, (far + near) / (near - far), 2 * far * near / (near - far)),
        (0, 0, -1, 0),
    ))

def orbit(direction, aspect):
    direction = Vector(direction).normalized()
    fit = FOV / 2 if aspect >= 1 else math.atan(math.tan(FOV / 2) * aspect)
    dist = float(ARGS.get("distance") or 0) or radius / math.sin(fit) * 1.1
    eye = center + direction * dist
    # The camera looks down its local -Z with local Y up; to_track_quat keeps
    # that Y as close to world Z as the direction allows, so the horizon stays level.
    rot = (center - eye).to_track_quat("-Z", "Y").to_matrix().to_4x4()
    view = (Matrix.Translation(eye) @ rot).inverted()
    return view, perspective(aspect, max(dist - radius * 3, dist * 0.01), dist + radius * 3)

ANGLES = {
    "front": (0, -1, 0), "back": (0, 1, 0), "right": (1, 0, 0), "left": (-1, 0, 0),
    # Top is tilted a hair toward -Y so "up" in the image is +Y, as in Blender's top view.
    "top": (0, -0.001, 1), "three_quarter": (1, -1, 0.7),
}

def direction_of(v):
    """A named angle, or any [x, y, z] direction from the target towards the eye."""
    if isinstance(v, str):
        return ANGLES.get(v)
    if isinstance(v, (list, tuple)) and len(v) == 3 and any(v):
        return tuple(float(c) for c in v)
    return None

def label(v):
    return v if isinstance(v, str) else "(" + ", ".join(f"{float(c):g}" for c in v) + ")"

def current_view():
    r3d = space.region_3d
    return r3d.view_matrix.copy(), r3d.window_matrix.copy()

def camera_view(w, h):
    cam = scene.camera
    if cam is None:
        return None
    win = cam.calc_matrix_camera(depsgraph, x=w, y=h,
                                 scale_x=scene.render.pixel_aspect_x, scale_y=scene.render.pixel_aspect_y)
    return cam.matrix_world.inverted(), win

_offscreen_cache = {}

def _get_offscreen(w, h):
    key = (w, h)
    off = _offscreen_cache.get(key)
    if off is None:
        off = gpu.types.GPUOffScreen(w, h)
        _offscreen_cache[key] = off
    return off

def draw(view, win, w, h):
    off = _get_offscreen(w, h)
    off.draw_view3d(scene, bpy.context.view_layer, space, region, view, win,
                    do_color_management=True)
    buf = off.texture_color.read()
    buf.dimensions = w * h * 4
    return np.array(buf, dtype=np.uint8).reshape(h, w, 4)

def sheet(tiles, cols):
    h, w = tiles[0].shape[:2]
    rows = math.ceil(len(tiles) / cols)
    gap = 4
    out = np.full((rows * h + (rows - 1) * gap, cols * w + (cols - 1) * gap, 4), 255, dtype=np.uint8)
    out[..., :3] = 20
    # Blender images are stored bottom row first, so the first tile goes top-left.
    for i, t in enumerate(tiles):
        r, c = divmod(i, cols)
        y = (rows - 1 - r) * (h + gap)
        x = c * (w + gap)
        out[y:y + h, x:x + w] = t
    return out

def _write_png_u8(rgba, filepath):
    import struct, zlib
    arr = rgba[::-1]
    opaque = int(arr[..., 3].min()) == 255
    px = np.ascontiguousarray(arr[..., :3] if opaque else arr)
    h, w, c = px.shape
    color_type = 2 if c == 3 else 6
    flat = px.reshape(h, w * c)
    out = np.empty((h, 1 + w * c), dtype=np.uint8)
    out[:, 0] = 2
    out[0, 1:] = flat[0]
    if h > 1:
        np.subtract(flat[1:], flat[:-1], out=out[1:, 1:], dtype=np.uint8)
    co = zlib.compressobj(1, zlib.DEFLATED, 15, 8, zlib.Z_FILTERED)
    idat = co.compress(memoryview(out)) + co.flush()
    def _chunk(tag, data):
        return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)
    ihdr = struct.pack(">IIBBBBB", w, h, 8, color_type, 0, 0, 0)
    with open(filepath, "wb") as f:
        f.write(b"\x89PNG\r\n\x1a\n" + _chunk(b"IHDR", ihdr) + _chunk(b"IDAT", idat) + _chunk(b"IEND", b""))

# Settings each mode changes, restored afterwards.
shading, overlay = space.shading, space.overlay
saved = []
def set_attr(obj, attr, value):
    if not hasattr(obj, attr):
        return
    saved.append((obj, attr, getattr(obj, attr)))
    try:
        setattr(obj, attr, value)
    except Exception:
        saved.pop()

requested = ARGS.get("shading")
# Rendered is a real render with the scene's engine, cut down to a quick one;
# the other shadings draw the viewport.
render = requested == "rendered"
shading_types = {"solid": "SOLID", "material": "MATERIAL", "wireframe": "SOLID", "xray": "SOLID"}
if requested in shading_types:
    set_attr(shading, "type", shading_types[requested])

# Samples per render: enough for denoising to give a clean picture. Angles and
# frames render once per tile, so each gets fewer.
QUICK_SAMPLES = 16 if mode in {"viewport", "camera"} else 8
QUICK_SECONDS = 8 if mode in {"viewport", "camera"} else 3
temp = {}  # the camera a render looks through, removed at the end

def setup_render():
    r = scene.render
    set_attr(r, "resolution_percentage", 100)
    set_attr(r, "use_border", False)
    set_attr(r, "use_motion_blur", False)
    # With strips in the sequencer, a render shows those instead of the scene.
    set_attr(r, "use_sequencer", False)
    for attr, value in (("file_format", "PNG"), ("color_mode", "RGBA"), ("color_depth", "8"), ("compression", 15)):
        set_attr(r.image_settings, attr, value)
    samples = None
    if r.engine == "CYCLES":
        c = scene.cycles
        set_attr(c, "samples", min(c.samples, QUICK_SAMPLES))
        set_attr(c, "use_adaptive_sampling", True)
        set_attr(c, "use_denoising", True)
        set_attr(c, "time_limit", min(c.time_limit or QUICK_SECONDS, QUICK_SECONDS))
        samples = c.samples
    elif hasattr(scene, "eevee") and "EEVEE" in r.engine:
        set_attr(scene.eevee, "taa_render_samples", min(scene.eevee.taa_render_samples, QUICK_SAMPLES))
        samples = scene.eevee.taa_render_samples
    # Render into a slot of its own, so the user's last render survives.
    result = next((i for i in bpy.data.images if i.type == "RENDER_RESULT"), None)
    if result is not None:
        slots = result.render_slots
        if not any(s.name == "MCP look" for s in slots):
            slots.new(name="MCP look")
        index = next((i for i, s in enumerate(slots) if s.name == "MCP look"), None)
        if index is not None:
            set_attr(slots, "active_index", index)
    info["render"] = {"engine": r.engine, "samples": samples, "seconds": 0.0}

def view_camera(view, win, w, h):
    """A temporary camera that sees what view and win see."""
    if "camera" not in temp:
        obj = bpy.data.objects.new("MCP look", bpy.data.cameras.new("MCP look"))
        scene.collection.objects.link(obj)
        temp["camera"] = obj
    obj = temp["camera"]
    cam, m, big = obj.data, win, max(w, h)
    eye = view.inverted()
    cam.sensor_fit = "AUTO"  # the angle spans the longer side
    if m[3][3] == 0:
        cam.type = "PERSP"
        cam.angle = 2 * math.atan(1 / (m[0][0] if w >= h else m[1][1]))
        cam.clip_start = m[2][3] / (m[2][2] - 1)
        cam.clip_end = m[2][3] / (m[2][2] + 1)
        cam.shift_x = m[0][2] * w / (2 * big)
        cam.shift_y = m[1][2] * h / (2 * big)
    else:
        cam.type = "ORTHO"
        cam.ortho_scale = 2 / (m[0][0] if w >= h else m[1][1])
        near, far = (m[2][3] + 1) / m[2][2], (m[2][3] - 1) / m[2][2]
        # An orthographic viewport sees behind its eye and a camera can't, so step back.
        back = max(0.0, 0.001 - near)
        eye = eye @ Matrix.Translation((0, 0, back))
        cam.clip_start, cam.clip_end = near + back, far + back
        cam.shift_x = -m[0][3] * w / (2 * big)
        cam.shift_y = -m[1][3] * h / (2 * big)
    obj.matrix_world = eye
    return obj

def render_through(cam, w, h, direct_filepath=None):
    import time
    r = scene.render
    set_attr(scene, "camera", cam)
    set_attr(r, "resolution_x", w)
    set_attr(r, "resolution_y", h)
    if cam is temp.get("camera"):
        set_attr(r, "pixel_aspect_x", 1.0)
        set_attr(r, "pixel_aspect_y", 1.0)
    start = time.perf_counter()
    if "FINISHED" not in bpy.ops.render.render(write_still=False):
        raise RuntimeError("the render was cancelled")
    info["render"]["seconds"] += time.perf_counter() - start
    result = next(i for i in bpy.data.images if i.type == "RENDER_RESULT")
    if direct_filepath is not None:
        result.save_render(direct_filepath, scene=scene)
        info["width"], info["height"] = w, h
        return None
    path = ARGS["filepath"] + ".tile.png"
    prev_comp = r.image_settings.compression
    try:
        r.image_settings.compression = 0
        result.save_render(path, scene=scene)
    finally:
        r.image_settings.compression = prev_comp
    img = bpy.data.images.load(path, check_existing=False)
    try:
        iw, ih = img.size
        buf = np.empty(iw * ih * 4, dtype=np.float32)
        img.pixels.foreach_get(buf)
    finally:
        bpy.data.images.remove(img)
        os.remove(path)
    return np.clip(np.rint(buf.reshape(ih, iw, 4) * 255.0), 0, 255).astype(np.uint8)

def draw_or_render(view, win, w, h, cam=None, direct_filepath=None):
    if not render:
        return draw(view, win, w, h)
    return render_through(cam or view_camera(view, win, w, h), w, h, direct_filepath=direct_filepath)

info = {"mode": mode, "targets": len(targets), "center": [round(v, 2) for v in center],
        "size": [round(v, 2) for v in (hi - lo)]}

if mode != "viewport":
    # The 3D cursor, light and camera gizmos and parent lines sit across generated views
    # and read as part of the scene.
    set_attr(overlay, "show_cursor", False)
    set_attr(overlay, "show_extras", False)
    set_attr(overlay, "show_relationship_lines", False)
    if mode == "camera" or ARGS.get("view") == "camera" or shading.type in {"RENDERED", "MATERIAL"}:
        # Grid, light and camera gizmos aren't part of what's being judged.
        set_attr(overlay, "show_overlays", False)
    engine = scene.render.engine
    if not render and shading.type == "RENDERED" and "EEVEE" not in engine and engine != "BLENDER_WORKBENCH":
        # Progressive engines like Cycles draw nothing into an offscreen view.
        return {"error": f"Rendered shading can't be captured with {engine}. Render and look at "
                         "image=\"Render Result\", use material shading, or switch the engine."}
frame_before = scene.frame_current

try:
    if render:
        setup_render()
    if requested == "wireframe":
        # Edges over a plain matcap surface: topology and form in one picture.
        set_attr(shading, "light", "MATCAP")
        set_attr(shading, "color_type", "SINGLE")
        set_attr(overlay, "show_overlays", True)
        set_attr(overlay, "show_wireframes", True)
        set_attr(overlay, "wireframe_threshold", 1.0)
    elif requested == "xray":
        set_attr(shading, "show_xray", True)
        set_attr(shading, "xray_alpha", 0.35)
        set_attr(overlay, "show_overlays", True)
        set_attr(overlay, "show_bones", True)
        rigs = {o for o in targets if o.type == "ARMATURE"}
        rigs |= {m.object for o in targets for m in getattr(o, "modifiers", [])
                 if m.type == "ARMATURE" and m.object}
        for o in rigs:
            set_attr(o, "show_in_front", True)

    if mode == "viewport":
        w, h = region.width, region.height
        s = min(1.0, max_size / max(w, h))
        w, h = max(1, int(w * s)), max(1, int(h * s))
        if render and space.region_3d.view_perspective == "CAMERA" and scene.camera:
            # Looking through the camera: render it, at the render's shape.
            rx, ry = scene.render.resolution_x, scene.render.resolution_y
            s = max_size / max(rx, ry)
            w, h = max(1, int(rx * s)), max(1, int(ry * s))
            image = draw_or_render(None, None, w, h, cam=scene.camera, direct_filepath=ARGS["filepath"])
        else:
            image = draw_or_render(*current_view(), w, h, direct_filepath=ARGS["filepath"] if render else None)
    elif mode == "camera":
        rx, ry = scene.render.resolution_x, scene.render.resolution_y
        s = max_size / max(rx, ry)
        w, h = max(1, int(rx * s)), max(1, int(ry * s))
        if ARGS.get("frame") is not None:
            # A key frame; the frame before is restored with everything else.
            scene.frame_set(int(ARGS["frame"]))
        cv = camera_view(w, h)
        if cv is None:
            return {"error": "The scene has no camera. Add one or use mode='angles'."}
        info["camera"] = scene.camera.name
        image = draw_or_render(cv[0], cv[1], w, h, cam=scene.camera, direct_filepath=ARGS["filepath"] if render else None)
    elif mode == "frames":
        start, end = scene.frame_start, scene.frame_end
        frames = ARGS.get("frames") or []
        if not frames:
            n = max(2, min(int(ARGS.get("frame_count") or 6), 12))
            frames = sorted({round(start + (end - start) * i / (n - 1)) for i in range(n)})
        frames = frames[:12]
        cols = 3 if len(frames) > 4 else 2
        w = max(64, max_size // cols)
        h = int(w * 0.75)
        use_camera = scene.camera is not None and ARGS.get("view") == "camera"
        tiles = []
        for f in frames:
            scene.frame_set(int(f))
            if use_camera:
                view, win = camera_view(w, h)
            elif direction_of(ARGS.get("view")):
                view, win = orbit(direction_of(ARGS["view"]), w / h)
            else:
                view, win = current_view()
            tiles.append(draw_or_render(view, win, w, h, cam=scene.camera if use_camera else None))
        info["frames"] = [int(f) for f in frames]
        image = sheet(tiles, cols)
    else:
        views = ARGS.get("views") or ["front", "right", "top", "three_quarter"]
        views = [v for v in views if direction_of(v)][:6] or ["three_quarter"]
        cols = 1 if len(views) == 1 else (3 if len(views) > 4 else 2)
        w = max(64, max_size // cols)
        h = w
        if len(views) == 1:
            image = draw_or_render(*orbit(direction_of(views[0]), 1.0), w, h,
                                   direct_filepath=ARGS["filepath"] if render else None)
            info["views"] = [label(views[0])]
        else:
            tiles = [draw_or_render(*orbit(direction_of(v), 1.0), w, h) for v in views]
            info["views"] = [label(v) for v in views]
            image = sheet(tiles, cols)
finally:
    for off in _offscreen_cache.values():
        try:
            off.free()
        except Exception:
            pass
    _offscreen_cache.clear()
    if scene.frame_current != frame_before:
        scene.frame_set(frame_before)
    for obj, attr, value in reversed(saved):
        try:
            setattr(obj, attr, value)
        except Exception:
            pass
    if "camera" in temp:
        data = temp["camera"].data
        bpy.data.objects.remove(temp["camera"])
        bpy.data.cameras.remove(data)

if image is not None:
    h, w = image.shape[:2]
    _write_png_u8(image, ARGS["filepath"])
    info["width"], info["height"] = w, h
return info
'''


# Bounding box of freshly imported objects, so a generation or import result
# says how big the thing is and whether it sits on the ground.
BOUNDS = r'''
import bpy
dg = bpy.context.evaluated_depsgraph_get()
out = []
for name in ARGS["names"]:
    o = bpy.data.objects.get(name)
    if o is None:
        continue
    objs = [o] + list(o.children_recursive)
    lo0 = lo1 = lo2 = float("inf")
    hi0 = hi1 = hi2 = float("-inf")
    found = False
    for x in objs:
        if x.type in {"MESH", "CURVE", "SURFACE", "FONT", "META", "CURVES", "POINTCLOUD", "VOLUME"}:
            ev = x.evaluated_get(dg)
            _pts = [ev.matrix_world @ Vector(c) for c in ev.bound_box]
            for p in _pts:
                if p[0] < lo0: lo0 = p[0]
                if p[1] < lo1: lo1 = p[1]
                if p[2] < lo2: lo2 = p[2]
                if p[0] > hi0: hi0 = p[0]
                if p[1] > hi1: hi1 = p[1]
                if p[2] > hi2: hi2 = p[2]
            found = True
    if not found:
        continue
    lo = [round(lo0, 3), round(lo1, 3), round(lo2, 3)]
    hi = [round(hi0, 3), round(hi1, 3), round(hi2, 3)]
    out.append({"name": o.name, "world_bounding_box": [lo, hi],
                "size": [round(hi[i] - lo[i], 3) for i in range(3)]})
return out
'''


# The layout video generate_video sends to H3: a viewport render through the
# scene camera over a frame range, in flat solid shading, written straight to
# an MP4 by Blender's own FFmpeg. H3 takes camera, motion and timing from it
# and invents the look. Every render setting it changes is restored.
CONTROL_VIDEO = r'''
import bpy, glob, os, time
scene = bpy.context.scene
r = scene.render
if scene.camera is None:
    return {"error": "The scene has no camera. Add one and frame the shot, then try again."}
start = scene.frame_start if ARGS.get("frame_start") is None else int(ARGS["frame_start"])
end = scene.frame_end if ARGS.get("frame_end") is None else int(ARGS["frame_end"])
if end < start:
    return {"error": f"frame_end ({end}) is before frame_start ({start})."}
fps = r.fps / (r.fps_base or 1.0)
seconds = (end - start + 1) / fps
limit = float(ARGS["max_seconds"])
if seconds > limit + 1e-6:
    return {"error": f"Frames {start}-{end} are {seconds:.1f} s at {fps:g} fps; a video is at most "
                     f"{limit:g} s ({int(limit * fps)} frames). Pass frame_start and frame_end for a shorter range."}
if seconds < 1:
    return {"error": f"Frames {start}-{end} are {seconds:.2f} s at {fps:g} fps; a video is at least 1 s."}

# Draw at most about 30 frames a second. H3 takes timing from the video's
# length, so every step-th frame written at fps/step keeps that the same.
step = next((s for s in range(1, 9) if r.fps % s == 0 and r.fps / s <= 30), 1)
# The render steps past an end off the lattice, so end on it.
last = start + (end - start) // step * step
# Even sides, which H.264 needs, at the render's shape.
long_side = int(ARGS.get("long_side") or 854)
rx, ry = r.resolution_x * r.pixel_aspect_x, r.resolution_y * r.pixel_aspect_y
s = long_side / max(rx, ry)
w, h = max(2, int(rx * s) // 2 * 2), max(2, int(ry * s) // 2 * 2)

out_dir = ARGS["directory"]
os.makedirs(out_dir, exist_ok=True)
for old in glob.glob(os.path.join(out_dir, "control*")):
    os.remove(old)

saved = []
def set_attr(obj, attr, value):
    if not hasattr(obj, attr):
        return
    saved.append((obj, attr, getattr(obj, attr)))
    try:
        setattr(obj, attr, value)
    except Exception:
        saved.pop()

frame_before = scene.frame_current
try:
    set_attr(scene, "use_preview_range", False)
    set_attr(scene, "frame_start", start)
    set_attr(scene, "frame_end", last)
    set_attr(scene, "frame_step", step)
    set_attr(r, "fps", r.fps // step)
    set_attr(r, "resolution_x", w)
    set_attr(r, "resolution_y", h)
    set_attr(r, "resolution_percentage", 100)
    set_attr(r, "pixel_aspect_x", 1.0)
    set_attr(r, "pixel_aspect_y", 1.0)
    set_attr(r, "use_border", False)
    set_attr(r, "use_stamp", False)
    set_attr(r, "film_transparent", False)
    set_attr(r, "use_file_extension", True)
    set_attr(r, "filepath", os.path.join(out_dir, "control_"))
    settings = r.image_settings
    # Blender 5.0 moved movies behind a media type.
    set_attr(settings, "media_type", "VIDEO")
    set_attr(settings, "file_format", "FFMPEG")
    if settings.file_format != "FFMPEG":
        return {"error": "This Blender can't write video files (it was built without FFmpeg)."}
    set_attr(settings, "color_mode", "RGB")
    ff = r.ffmpeg
    set_attr(ff, "format", "MPEG4")
    set_attr(ff, "codec", "H264")
    set_attr(ff, "constant_rate_factor", "MEDIUM")
    set_attr(ff, "ffmpeg_preset", "GOOD")
    set_attr(ff, "audio_codec", "NONE")

    began = time.perf_counter()
    window = bpy.context.window or next(iter(bpy.context.window_manager.windows), None)
    if window is not None and hasattr(bpy.context, "temp_override"):
        with bpy.context.temp_override(window=window, screen=window.screen):
            result = bpy.ops.render.opengl(animation=True, view_context=False)
    else:
        result = bpy.ops.render.opengl(animation=True, view_context=False)
    if "FINISHED" not in result:
        return {"error": "The viewport render was cancelled."}
    took = time.perf_counter() - began
finally:
    # Twice, in case a value only takes once others are back. A scene that
    # never wrote video reports codec NONE, which can't be set: it keeps H.264,
    # which only matters once its output is a video.
    for _ in range(2):
        for obj, attr, value in reversed(saved):
            try:
                if getattr(obj, attr) != value:
                    setattr(obj, attr, value)
            except Exception:
                pass
    if scene.frame_current != frame_before:
        scene.frame_set(frame_before)

movies = sorted(glob.glob(os.path.join(out_dir, "control*")), key=os.path.getmtime)
if not movies or not os.path.getsize(movies[-1]):
    return {"error": "The viewport render finished without writing a video."}
frames = len(range(start, last + 1, step))
return {"path": movies[-1], "frame_start": start, "frame_end": end, "frames": frames,
        "fps": round(fps / step, 3), "seconds": round(seconds, 2), "width": w, "height": h,
        "camera": scene.camera.name, "render_seconds": round(took, 1)}
'''
