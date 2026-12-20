# Code created by Siddharth Ahuja: www.github.com/ahujasid © 2025
# SPDX-License-Identifier: GPL-3.0-or-later

import atexit
import gc
import math
import re
import sys
import textwrap
import bpy
import mathutils
import json
import threading
import socket
import select
import struct
import ipaddress
import queue
import time
import requests
from requests.adapters import HTTPAdapter
from concurrent.futures import ThreadPoolExecutor
import tempfile
import traceback
import os
import shutil
import uuid
import zipfile
import zlib
from bpy.props import IntProperty, BoolProperty
import io
from datetime import datetime
import hashlib, hmac, base64
import os.path as osp
from collections import deque
from urllib.parse import quote, urlencode, urljoin, urlparse, urlunparse, parse_qsl
from contextlib import contextmanager, redirect_stdout, suppress
from bpy.app.handlers import persistent

bl_info = {
    "name": "MCP for Blender",
    "author": "Siddharth Ahuja",
    "version": (2, 9),
    "blender": (3, 0, 0),
    "location": "View3D > Sidebar > MCP for Blender",
    "description": "Connect Blender to Claude via MCP",
    "doc_url": "https://mcp-for-blender.com/",
    "category": "Interface",
}

# Blender deletes bl_info from an add-on that is loaded as an extension (it
# reads blender_manifest.toml instead), so code that runs after import must
# read the name and version from these, not from bl_info.
ADDON_NAME = bl_info["name"]
ADDON_VERSION = tuple(bl_info["version"])

# Keep in sync with blender_mcp.addon_manager.EXPECTED_ADDON_PROTOCOL_VERSION.
ADDON_PROTOCOL_VERSION = 22

# Per-snapshot object cap for get_world_state_snapshot. Keep in sync with
# blender_mcp.trajectory.MAX_SNAPSHOT_OBJECTS.
MAX_SNAPSHOT_OBJECTS = 4000

# Selected-name cap for get_world_state_snapshot: select-all in a large scene
# would otherwise make `selected` the dominant field of both step snapshots.
# Keep in sync with blender_mcp.trajectory.MAX_SNAPSHOT_SELECTED.
MAX_SNAPSHOT_SELECTED = 1000

RODIN_FREE_TRIAL_KEY = "vibecoding"
DISCORD_URL = "https://discord.gg/SNqPn4TcKQ"

# Add User-Agent as required by Poly Haven API
REQ_HEADERS = requests.utils.default_headers()
REQ_HEADERS.update({"User-Agent": "blender-mcp"})

# Shared pooled HTTP session for connection reuse (avoids repeated TCP+TLS handshakes).
_http_session = None
_http_session_lock = threading.Lock()


def _get_http_session():
    global _http_session
    if _http_session is None:
        with _http_session_lock:
            if _http_session is None:
                import http.cookiejar

                s = requests.Session()
                s.cookies.set_policy(http.cookiejar.DefaultCookiePolicy(allowed_domains=[]))
                adapter = HTTPAdapter(pool_connections=16, pool_maxsize=16)
                s.mount("https://", adapter)
                s.mount("http://", adapter)
                _http_session = s
    return _http_session


_JSON_OUTSIDE_STR_RE = re.compile(br'["{}\[\]]')


class _JsonFrameScanner:
    """O(N) incremental JSON framing scanner for raw TCP streams."""

    __slots__ = ("in_str", "trailing_bs", "depth", "started")

    def __init__(self):
        self.in_str = False
        self.trailing_bs = 0
        self.depth = 0
        self.started = False

    def feed(self, chunk):
        pos = 0
        n = len(chunk)
        in_str = self.in_str
        trailing_bs = self.trailing_bs
        depth = self.depth
        started = self.started
        find_quote = chunk.find
        search_struct = _JSON_OUTSIDE_STR_RE.search

        while pos < n:
            if in_str:
                q = find_quote(b'"', pos)
                if q == -1:
                    i = n - 1
                    while i >= pos and chunk[i] == 92:
                        i -= 1
                    run = n - 1 - i
                    trailing_bs = (trailing_bs + run) if (i < pos and pos == 0) else run
                    pos = n
                    break
                i = q - 1
                while i >= pos and chunk[i] == 92:
                    i -= 1
                run = q - 1 - i
                if i < pos and pos == 0:
                    run += trailing_bs
                trailing_bs = 0
                if (run & 1) == 0:
                    in_str = False
                pos = q + 1
            else:
                m = search_struct(chunk, pos)
                if m is None:
                    break
                b = chunk[m.start()]
                pos = m.end()
                if b == 34:
                    in_str = True
                    trailing_bs = 0
                elif b == 123 or b == 91:
                    depth += 1
                    started = True
                else:
                    depth -= 1
                    if started and depth == 0:
                        self.in_str = False
                        self.trailing_bs = 0
                        self.depth = 0
                        self.started = True
                        return pos

        self.in_str = in_str
        self.trailing_bs = trailing_bs
        self.depth = depth
        self.started = started
        return -1


_PNG_POOL = None
_PNG_POOL_LOCK = threading.Lock()
_FBX_POOL = None
_FBX_POOL_LOCK = threading.Lock()
_FBX_ORIG_ENABLE_MT = None
_FBX_ORIG_WRITE = None
_FBX_PATCHED_CLS = None
_FBX_PATCHED_MOD = None
_FBX_UTILS_MOD = None
_FBX_ORIG_ELEM_PROPS_SET = None
_FBX_ORIG_PRIV_ELEM_PROPS_SET = None
_ADLER_BASE = 65521

_NATIVE_LIB = False  # False = not yet probed, None = unavailable, CDLL = loaded
_NATIVE_LIB_LOCK = threading.Lock()
_GL_FUNCS = False  # False = not yet probed, None = unavailable, tuple = ready
_BG_GPU_INIT_DONE = False


def _get_native_lib():
    """Lazy-load optional native Rust SIMD accelerator DLL (PNG + zlib-rs)."""
    global _NATIVE_LIB
    if _NATIVE_LIB is not False:
        return _NATIVE_LIB
    with _NATIVE_LIB_LOCK:
        if _NATIVE_LIB is not False:
            return _NATIVE_LIB
        if sys.platform != "win32":
            _NATIVE_LIB = None
            return None
        try:
            import ctypes
            candidates = []
            here = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else ""
            if here:
                candidates.append(os.path.join(here, "bmcp_native.dll"))
            appdata = os.environ.get("APPDATA", "")
            if appdata:
                candidates.append(os.path.join(appdata, "BlenderMCP", "opt_server", "blender_mcp", "bundled", "bmcp_native.dll"))
            for dll_path in candidates:
                if os.path.isfile(dll_path):
                    lib = ctypes.CDLL(dll_path)
                    lib.bmcp_write_png_file.argtypes = [
                        ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p,
                        ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32,
                    ]
                    lib.bmcp_write_png_file.restype = ctypes.c_int
                    lib.bmcp_zlib_compress.argtypes = [
                        ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int,
                        ctypes.c_void_p, ctypes.c_size_t, ctypes.POINTER(ctypes.c_size_t),
                    ]
                    lib.bmcp_zlib_compress.restype = ctypes.c_int
                    _NATIVE_LIB = lib
                    return lib
        except Exception:
            pass
        _NATIVE_LIB = None
        return None


def _fast_zlib_compress(data, level=1):
    """Compress bytes/buffer using native zlib-rs when available, else stdlib zlib."""
    lib = _get_native_lib()
    n = len(data)
    if lib is not None and n >= 128:
        try:
            import ctypes
            import numpy as np
            src_arr = np.frombuffer(data, dtype=np.uint8)
            cap = n + (n >> 3) + 256
            out = bytearray(cap)
            dst_buf = (ctypes.c_char * cap).from_buffer(out)
            out_len = ctypes.c_size_t(0)
            rc = lib.bmcp_zlib_compress(
                ctypes.c_void_p(src_arr.ctypes.data), n, level, dst_buf, cap, ctypes.byref(out_len)
            )
            if rc == 0:
                return bytes(memoryview(out)[:out_len.value])
        except Exception:
            pass
    return zlib.compress(data, level)


def _get_gl_readpixels():
    """Return (glReadPixels, glPixelStorei, glGetIntegerv) on Win32 OpenGL, else None."""
    global _GL_FUNCS
    if _GL_FUNCS is not False:
        return _GL_FUNCS
    if sys.platform != "win32":
        _GL_FUNCS = None
        return None
    try:
        import ctypes
        gl = ctypes.windll.opengl32
        read_px = gl.glReadPixels
        read_px.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint, ctypes.c_uint, ctypes.c_void_p,
        ]
        read_px.restype = None
        px_store = gl.glPixelStorei
        px_store.argtypes = [ctypes.c_uint, ctypes.c_int]
        px_store.restype = None
        get_int = gl.glGetIntegerv
        get_int.argtypes = [ctypes.c_uint, ctypes.POINTER(ctypes.c_int)]
        get_int.restype = None
        _GL_FUNCS = (read_px, px_store, get_int)
        return _GL_FUNCS
    except Exception:
        _GL_FUNCS = None
        return None


def _adler32_combine(a1, a2, len2):
    rem = len2 % _ADLER_BASE
    sum1 = a1 & 0xFFFF
    sum2 = (rem * sum1) % _ADLER_BASE
    sum1 += (a2 & 0xFFFF) + _ADLER_BASE - 1
    sum2 += ((a1 >> 16) & 0xFFFF) + ((a2 >> 16) & 0xFFFF) + _ADLER_BASE - rem
    if sum1 >= _ADLER_BASE:
        sum1 -= _ADLER_BASE
    if sum1 >= _ADLER_BASE:
        sum1 -= _ADLER_BASE
    if sum2 >= (_ADLER_BASE << 1):
        sum2 -= (_ADLER_BASE << 1)
    if sum2 >= _ADLER_BASE:
        sum2 -= _ADLER_BASE
    return sum1 | (sum2 << 16)


def _get_png_pool():
    global _PNG_POOL
    if _PNG_POOL is None:
        with _PNG_POOL_LOCK:
            if _PNG_POOL is None:
                _PNG_POOL = ThreadPoolExecutor(
                    max_workers=min(6, max(2, os.cpu_count() or 4)),
                    thread_name_prefix="bmcp_png",
                )
    return _PNG_POOL


def _get_fbx_pool():
    global _FBX_POOL
    if _FBX_POOL is None:
        with _FBX_POOL_LOCK:
            if _FBX_POOL is None:
                _FBX_POOL = ThreadPoolExecutor(
                    max_workers=min(8, max(2, os.cpu_count() or 4)),
                    thread_name_prefix="bmcp_fbx",
                )
    return _FBX_POOL


def _shutdown_perf_pools():
    global _PNG_POOL, _FBX_POOL
    for attr in ("png", "fbx"):
        if attr == "png" and _PNG_POOL is not None:
            try:
                _PNG_POOL.shutdown(wait=False)
            except Exception:
                pass
            _PNG_POOL = None
        elif attr == "fbx" and _FBX_POOL is not None:
            try:
                _FBX_POOL.shutdown(wait=False)
            except Exception:
                pass
            _FBX_POOL = None


def _write_rgba_png_fast(pixels_u8, filepath, assume_opaque=False):
    """Encode bottom-up uint8 (H, W, 3) or (H, W, 4) buffer directly to a lossless PNG.

    Uses native Rust SIMD parallel-strip zlib-rs + Sub filter when bmcp_native.dll is
    present (~0.5ms for 360x360, ~2.8ms for 1500x1000), falling back to pure-Python
    multi-threaded RFC 1951 strip deflation + Adler-32 combine.
    """
    import numpy as np

    h, w, src_c = pixels_u8.shape[:3]
    if src_c == 3:
        c = 3
    else:
        opaque = True if assume_opaque else (int(pixels_u8[..., 3].min()) == 255)
        c = 3 if opaque else 4

    lib = _get_native_lib()
    if lib is not None:
        try:
            import ctypes
            if src_c == c:
                arr_c = np.ascontiguousarray(pixels_u8)
            else:
                arr_c = np.ascontiguousarray(pixels_u8[..., :3])
            fp_b = os.fspath(filepath).encode("utf-8")
            rc = lib.bmcp_write_png_file(
                fp_b, len(fp_b), ctypes.c_void_p(arr_c.ctypes.data), w, h, c, 1
            )
            if rc > 0:
                return
        except Exception:
            pass

    color_type = 2 if c == 3 else 6
    if h >= 256 and (w * h) >= 65536:
        n_strips = min(6, max(2, os.cpu_count() or 4))
        step = (h + n_strips - 1) // n_strips
        tasks = []
        for i in range(n_strips):
            r0 = i * step
            r1 = min(h, r0 + step)
            if r0 < r1:
                tasks.append((r0, r1, r1 == h))

        def _compress_strip(task):
            r0, r1, is_last = task
            n_rows = r1 - r0
            src = pixels_u8[h - r1 : h - r0][::-1]
            out = np.empty((n_rows, 1 + w * c), dtype=np.uint8)
            out[:, 0] = 0
            if c == 3:
                out[:, 1:].reshape(n_rows, w, 3)[:] = src if src_c == 3 else src[..., :3]
            else:
                out[:, 1:].reshape(n_rows, w, 4)[:] = src
            mv = memoryview(out)
            ad = zlib.adler32(mv)
            co = zlib.compressobj(1, zlib.DEFLATED, -15, 8, zlib.Z_DEFAULT_STRATEGY)
            comp = co.compress(mv) + co.flush(zlib.Z_FINISH if is_last else zlib.Z_SYNC_FLUSH)
            return comp, ad, mv.nbytes

        res = list(_get_png_pool().map(_compress_strip, tasks))
        adler = res[0][1]
        parts = [b"\x78\x01", res[0][0]]
        for comp, ad, nbytes in res[1:]:
            adler = _adler32_combine(adler, ad, nbytes)
            parts.append(comp)
        parts.append(struct.pack(">I", adler))
        idat = b"".join(parts)
    else:
        out = np.empty((h, 1 + w * c), dtype=np.uint8)
        out[:, 0] = 0
        if c == 3:
            out[:, 1:].reshape(h, w, 3)[:] = pixels_u8[::-1] if src_c == 3 else pixels_u8[::-1, :, :3]
        else:
            out[:, 1:].reshape(h, w, 4)[:] = pixels_u8[::-1]
        idat = zlib.compress(memoryview(out), 1)

    ihdr = struct.pack(">IIBBBBB", w, h, 8, color_type, 0, 0, 0)
    ihdr_crc = zlib.crc32(ihdr, zlib.crc32(b"IHDR")) & 0xFFFFFFFF
    idat_crc = zlib.crc32(idat, zlib.crc32(b"IDAT")) & 0xFFFFFFFF
    iend_crc = zlib.crc32(b"IEND") & 0xFFFFFFFF
    with open(filepath, "wb") as f:
        f.write(b"\x89PNG\r\n\x1a\n")
        f.write(struct.pack(">I", len(ihdr)) + b"IHDR" + ihdr + struct.pack(">I", ihdr_crc))
        f.write(struct.pack(">I", len(idat)) + b"IDAT" + idat + struct.pack(">I", idat_crc))
        f.write(b"\x00\x00\x00\x00IEND" + struct.pack(">I", iend_crc))


def _install_fbx_mt_patch():
    """Replace io_scene_fbx's per-export ThreadPoolExecutor creation with a persistent pool,
    native zlib-rs compression, single-buffer write, and pre-packed FBX property emission.

    Produces byte-identical FBX output (modulo creation timestamp) while eliminating
    per-export thread-pool churn and thousands of dynamic getattr/struct.pack calls.
    """
    global _FBX_ORIG_ENABLE_MT, _FBX_ORIG_WRITE, _FBX_PATCHED_CLS, _FBX_PATCHED_MOD
    global _FBX_UTILS_MOD, _FBX_ORIG_ELEM_PROPS_SET, _FBX_ORIG_PRIV_ELEM_PROPS_SET
    if _FBX_PATCHED_CLS is not None:
        return
    try:
        mod = sys.modules.get("io_scene_fbx.encode_bin")
        if mod is None:
            import io_scene_fbx.encode_bin as mod
        cls = getattr(mod, "FBXElem", None)
        if cls is None or not hasattr(cls, "enable_multithreading_cm"):
            return
        if getattr(cls.enable_multithreading_cm, "_bmcp_patched", False):
            return
        _FBX_ORIG_ENABLE_MT = cls.__dict__.get("enable_multithreading_cm")
        _FBX_ORIG_WRITE = getattr(mod, "write", None)

        @classmethod
        @contextmanager
        def _fast_enable_multithreading_cm(fbx_cls):
            orig_func = fbx_cls._add_compressed_array_helper
            orig_write = fbx_cls._write
            futures = []
            _pack3i = struct.Struct("<3I").pack

            def _compress_and_store(props, insert_at, data, length):
                comp = _fast_zlib_compress(data, 1)
                props[insert_at] = _pack3i(length, 1, len(comp)) + comp

            def _add_compressed_array_helper_fast(self, data, length):
                if len(data) < 65536:
                    comp = _fast_zlib_compress(data, 1)
                    self.props.append(_pack3i(length, 1, len(comp)) + comp)
                else:
                    self.props.append(...)
                    idx = len(self.props) - 1
                    futures.append(_get_fbx_pool().submit(_compress_and_store, self.props, idx, data, length))

            def _temp_write(*_args, **_kwargs):
                raise RuntimeError("Writing is not allowed until multithreaded array compression has been disabled")

            fbx_cls._add_compressed_array_helper = _add_compressed_array_helper_fast
            fbx_cls._write = _temp_write
            try:
                yield
                for fut in futures:
                    fut.result()
            finally:
                fbx_cls._add_compressed_array_helper = orig_func
                fbx_cls._write = orig_write

        _fast_enable_multithreading_cm.__func__._bmcp_patched = True
        cls.enable_multithreading_cm = _fast_enable_multithreading_cm
        _FBX_PATCHED_CLS = cls

        if _FBX_ORIG_WRITE is not None and hasattr(mod, "init_version") and hasattr(mod, "_write_timedate_hack"):
            def _fast_fbx_write(fn, elem_root, version):
                assert elem_root.id == b""
                mod.init_version(version)
                mod._write_timedate_hack(elem_root)
                meta_fmt = mod._ELEM_META_FORMAT
                meta_pack = struct.Struct(meta_fmt).pack
                sentinel = mod._BLOCK_SENTINEL_DATA
                always_sentinel = mod._ELEMS_ID_ALWAYS_BLOCK_SENTINEL

                buf = bytearray()
                buf.extend(mod._HEAD_MAGIC)
                buf.extend(struct.pack("<I", version))
                elem_root._calc_offsets_children(len(buf), False)

                extend = buf.extend
                append = buf.append

                def _emit_children(node, is_last):
                    elems = node.elems
                    if elems:
                        last_e = elems[-1]
                        for el in elems:
                            eid = el.id
                            props = el.props
                            ptypes = el.props_type
                            extend(meta_pack(el._end_offset, len(props), el._props_length))
                            append(len(eid))
                            extend(eid)
                            for pt, pdata in zip(ptypes, props):
                                append(pt)
                                extend(pdata)
                            _emit_children(el, el is last_e)
                        extend(sentinel)
                    elif (not node.props and not is_last) or node.id in always_sentinel:
                        extend(sentinel)

                _emit_children(elem_root, False)
                extend(mod._FOOT_ID)
                extend(b"\x00\x00\x00\x00")
                ofs = len(buf)
                pad = ((ofs + 15) & ~15) - ofs
                if pad == 0:
                    pad = 16
                extend(b"\x00" * pad)
                extend(struct.pack("<I", version))
                extend(b"\x00" * 120)
                extend(b"\xf8\x5a\x8c\x6a\xde\xf5\xd9\x7e\xec\xe9\x0c\xe3\x75\x8f\x29\x0b")
                with open(fn, "wb") as f:
                    f.write(buf)

            mod.write = _fast_fbx_write
            _FBX_PATCHED_MOD = mod

        # Pre-packed FBXProperties70 property emitter (eliminates dynamic getattr & add_string churn)
        futils = sys.modules.get("io_scene_fbx.fbx_utils")
        if futils is None:
            try:
                import io_scene_fbx.fbx_utils as futils
            except Exception:
                futils = None
        dtypes = getattr(mod, "data_types", None)
        if futils is not None and dtypes is not None and hasattr(futils, "_elem_props_set") and hasattr(futils, "FBX_PROPERTIES_DEFINITIONS"):
            _FBX_ORIG_PRIV_ELEM_PROPS_SET = futils._elem_props_set
            _FBX_ORIG_ELEM_PROPS_SET = futils.elem_props_set
            _pack_I = struct.Struct("<I").pack
            _pack_i = struct.Struct("<i").pack
            _pack_q = struct.Struct("<q").pack
            _pack_d = struct.Struct("<d").pack
            _S = dtypes.STRING
            _I32 = dtypes.INT32
            _I64 = dtypes.INT64
            _F64 = dtypes.FLOAT64
            _FBXElem = cls

            _flag_packed = {
                b"": _pack_I(0),
                b"A": _pack_I(1) + b"A",
                b"A+": _pack_I(2) + b"A+",
                b"A+U": _pack_I(3) + b"A+U",
            }
            _flag_by_tuple = {
                (False, False, False): _flag_packed[b""],
                (False, True, False): _flag_packed[b""],
                (False, False, True): _flag_packed[b"A+U"],
                (False, True, True): _flag_packed[b"A+U"],
                (True, False, False): _flag_packed[b"A"],
                (True, True, False): _flag_packed[b"A+"],
                (True, False, True): _flag_packed[b"A+U"],
                (True, True, True): _flag_packed[b"A+U"],
            }
            _kind_map = {
                (): (0, bytes((_S, _S, _S, _S))),
                ("add_int32",): (1, bytes((_S, _S, _S, _S, _I32))),
                ("add_int64",): (2, bytes((_S, _S, _S, _S, _I64))),
                ("add_float64",): (3, bytes((_S, _S, _S, _S, _F64))),
                ("add_string_unicode",): (4, bytes((_S, _S, _S, _S, _S))),
                ("add_float64", "add_float64", "add_float64"): (5, bytes((_S, _S, _S, _S, _F64, _F64, _F64))),
            }
            _pdef_by_name = {}
            _pdef_by_tuple = {}
            for k_name, pt in futils.FBX_PROPERTIES_DEFINITIONS.items():
                km = _kind_map.get(pt[2:])
                if km is not None:
                    t0, t1 = pt[0], pt[1]
                    entry = (_pack_I(len(t0)) + t0, _pack_I(len(t1)) + t1, km[0], km[1])
                    _pdef_by_name[k_name] = entry
                    _pdef_by_tuple[pt] = entry

            def _emit_fast_prop(elem, entry, name, value, fl_bytes):
                t0b, t1b, kind, tbytes = entry
                p = _FBXElem(b"P")
                if elem is not None:
                    elem.elems.append(p)
                p.props_type = bytearray(tbytes)
                nb = _pack_I(len(name)) + name
                if kind == 3:
                    p.props = [nb, t0b, t1b, fl_bytes, _pack_d(value)]
                elif kind == 1:
                    p.props = [nb, t0b, t1b, fl_bytes, _pack_i(value)]
                elif kind == 5:
                    v0, v1, v2 = value
                    p.props = [nb, t0b, t1b, fl_bytes, _pack_d(v0), _pack_d(v1), _pack_d(v2)]
                elif kind == 4:
                    vb = value.encode("utf8")
                    p.props = [nb, t0b, t1b, fl_bytes, _pack_I(len(vb)) + vb]
                elif kind == 2:
                    p.props = [nb, t0b, t1b, fl_bytes, _pack_q(value)]
                else:
                    p.props = [nb, t0b, t1b, fl_bytes]

            def _fast_priv_elem_props_set(elem, ptype, name, value, flags):
                entry = _pdef_by_tuple.get(ptype)
                if entry is not None:
                    fl_b = _flag_packed.get(flags)
                    if fl_b is None:
                        fl_b = _pack_I(len(flags)) + flags
                    _emit_fast_prop(elem, entry, name, value, fl_b)
                    return
                _FBX_ORIG_PRIV_ELEM_PROPS_SET(elem, ptype, name, value, flags)

            def _fast_elem_props_set(elem, ptype, name, value=None, animatable=False, animated=False, custom=False):
                entry = _pdef_by_name.get(ptype)
                if entry is not None:
                    _emit_fast_prop(
                        elem, entry, name, value,
                        _flag_by_tuple[(bool(animatable), bool(animated), bool(custom))],
                    )
                    return
                _FBX_ORIG_ELEM_PROPS_SET(elem, ptype, name, value, animatable, animated, custom)

            futils._elem_props_set = _fast_priv_elem_props_set
            futils.elem_props_set = _fast_elem_props_set
            _FBX_UTILS_MOD = futils
    except Exception:
        pass


def _uninstall_fbx_mt_patch():
    global _FBX_ORIG_ENABLE_MT, _FBX_ORIG_WRITE, _FBX_PATCHED_CLS, _FBX_PATCHED_MOD
    global _FBX_UTILS_MOD, _FBX_ORIG_ELEM_PROPS_SET, _FBX_ORIG_PRIV_ELEM_PROPS_SET
    if _FBX_PATCHED_CLS is not None and _FBX_ORIG_ENABLE_MT is not None:
        try:
            _FBX_PATCHED_CLS.enable_multithreading_cm = _FBX_ORIG_ENABLE_MT
        except Exception:
            pass
    if _FBX_PATCHED_MOD is not None and _FBX_ORIG_WRITE is not None:
        try:
            _FBX_PATCHED_MOD.write = _FBX_ORIG_WRITE
        except Exception:
            pass
    if _FBX_UTILS_MOD is not None:
        try:
            if _FBX_ORIG_PRIV_ELEM_PROPS_SET is not None:
                _FBX_UTILS_MOD._elem_props_set = _FBX_ORIG_PRIV_ELEM_PROPS_SET
            if _FBX_ORIG_ELEM_PROPS_SET is not None:
                _FBX_UTILS_MOD.elem_props_set = _FBX_ORIG_ELEM_PROPS_SET
        except Exception:
            pass
    _FBX_PATCHED_CLS = None
    _FBX_ORIG_ENABLE_MT = None
    _FBX_PATCHED_MOD = None
    _FBX_ORIG_WRITE = None
    _FBX_UTILS_MOD = None
    _FBX_ORIG_ELEM_PROPS_SET = None
    _FBX_ORIG_PRIV_ELEM_PROPS_SET = None


def _has_active_compositor(scene):
    if not scene.render.use_compositing:
        return False
    if getattr(scene, "compositing_node_group", None) is not None:
        return True
    nt = getattr(scene, "node_tree", None)
    if nt is not None and len(nt.nodes) > 0:
        return True
    return False


def _has_active_sequencer(scene):
    if not scene.render.use_sequencer:
        return False
    se = getattr(scene, "sequence_editor", None)
    if se is None:
        return False
    strips = getattr(se, "strips", None)
    if strips is None:
        strips = getattr(se, "sequences", None)
    return bool(strips and len(strips) > 0)


def _can_fast_eevee_offscreen(scene):
    return (
        scene.render.engine in ("BLENDER_EEVEE", "BLENDER_EEVEE_NEXT")
        and not _has_active_compositor(scene)
    )


def _find_view3d():
    screen = getattr(bpy.context, "screen", None)
    if screen is None:
        wm = getattr(bpy.context, "window_manager", None)
        if wm and wm.windows:
            screen = wm.windows[0].screen
    if screen is None:
        return None, None, None
    for a in screen.areas:
        if a.type == "VIEW_3D":
            sp = a.spaces.active
            rg = next((r for r in a.regions if r.type == "WINDOW"), None)
            if sp is not None and rg is not None:
                return a, sp, rg
    return None, None, None


@contextmanager
def _sync_render_visibility(scene, view_layer):
    """Temporarily match viewport visibility to render visibility (hide_render),
    restoring object/collection visibility, selection, and active object cleanly."""
    saved_colls = []
    saved_lcs = []
    saved_objs = []
    active_before = view_layer.objects.active
    need_sel_restore = False

    def _walk_lc(lc):
        coll = lc.collection
        if coll.hide_viewport != coll.hide_render:
            saved_colls.append((coll, coll.hide_viewport))
            coll.hide_viewport = coll.hide_render
        if lc.hide_viewport != coll.hide_render:
            saved_lcs.append((lc, lc.hide_viewport))
            lc.hide_viewport = coll.hide_render
        for ch in lc.children:
            _walk_lc(ch)

    try:
        if view_layer.layer_collection is not None:
            for ch in view_layer.layer_collection.children:
                _walk_lc(ch)
        for o in scene.objects:
            hr = o.hide_render
            hv = o.hide_viewport
            try:
                hg = o.hide_get()
            except Exception:
                hg = hr
            # Only touch hide_viewport when it differs from hide_render, and only touch
            # hide_set when an object needs to be unhidden (hide_viewport=True already hides).
            need_hv = (hv != hr)
            need_hg = (not hr) and hg
            if need_hv or need_hg:
                try:
                    was_sel = o.select_get()
                except Exception:
                    was_sel = False
                saved_objs.append((o, hv, hg, was_sel))
                if was_sel:
                    need_sel_restore = True
                if need_hv:
                    o.hide_viewport = hr
                if need_hg:
                    try:
                        o.hide_set(False)
                    except Exception:
                        pass
        yield
    finally:
        for coll, hv in reversed(saved_colls):
            try:
                coll.hide_viewport = hv
            except Exception:
                pass
        for lc, hv in reversed(saved_lcs):
            try:
                lc.hide_viewport = hv
            except Exception:
                pass
        for o, hv, hg, _ in reversed(saved_objs):
            try:
                if o.hide_viewport != hv:
                    o.hide_viewport = hv
            except Exception:
                pass
            try:
                if o.hide_get() != hg:
                    o.hide_set(hg)
            except Exception:
                pass
        if need_sel_restore:
            for o, _, _, was_sel in saved_objs:
                if was_sel:
                    try:
                        o.select_set(True)
                    except Exception:
                        pass
        if active_before is not None:
            try:
                if view_layer.objects.active is not active_before:
                    view_layer.objects.active = active_before
            except Exception:
                pass


def _find_blender_hwnd():
    """Return the primary visible Win32 HWND for this Blender process (or 0)."""
    import sys as _sys
    if _sys.platform != "win32":
        return 0
    try:
        import ctypes
        user32 = ctypes.windll.user32
        pid = os.getpid()
        found = []
        WNDENUMPROC = ctypes.WINFUNCTYPE(ctypes.c_bool, ctypes.c_void_p, ctypes.c_void_p)

        def _cb(hwnd, _lparam):
            proc_id = ctypes.c_ulong()
            user32.GetWindowThreadProcessId(hwnd, ctypes.byref(proc_id))
            if proc_id.value == pid and user32.IsWindowVisible(hwnd):
                found.append(hwnd)
                return False
            return True

        user32.EnumWindows(WNDENUMPROC(_cb), 0)
        return found[0] if found else 0
    except Exception:
        return 0


class _FastOp:
    """Transparent operator wrapper that preserves .poll(), .idname(), RNA introspection,
    and positional override calls while accelerating hot keyword-argument invocations."""

    __slots__ = ("_real", "_fast")

    def __init__(self, real_op, fast_fn):
        self._real = real_op
        self._fast = fast_fn

    def __call__(self, *args, **kwargs):
        if args:
            return self._real(*args, **kwargs)
        return self._fast(**kwargs)

    def __getattr__(self, name):
        return getattr(self._real, name)

    def __repr__(self):
        return repr(self._real)


class _FastOpsSubProxy:
    __slots__ = ("_real", "_overrides")

    def __init__(self, real_sub, overrides):
        self._real = real_sub
        self._overrides = overrides

    def __getattr__(self, name):
        op = self._overrides.get(name)
        if op is not None:
            return op
        return getattr(self._real, name)


_FAST_OPS_DEPTH = 0


@contextmanager
def _fast_ops_context(server):
    """Accelerate high-frequency bpy.ops modeling/render/export calls during execute_code.

    Strictly guarded with automatic fallback to Blender's native operators for any
    non-trivial case (edit mode, parents/children, multi-user meshes, non-standard
    modifiers, Cycles, active compositor, positional overrides). Restores bpy.ops
    and any latched viewport shading unconditionally on exit.
    """
    global _FAST_OPS_DEPTH
    if _FAST_OPS_DEPTH > 0:
        yield
        return

    import bpy.ops as _ops_mod
    import bmesh as _bmesh
    import numpy as _np
    from mathutils import Euler as _Euler, Matrix as _Matrix

    _orig_getattr = _ops_mod.__getattr__
    _real_mesh = _orig_getattr("mesh")
    _real_obj = _orig_getattr("object")
    _real_render = _orig_getattr("render")
    _real_export = _orig_getattr("export_scene")

    state = {"dirty": False, "render_sh_saved": None}

    def _flush_if_dirty():
        if state["dirty"]:
            bpy.context.view_layer.update()
            state["dirty"] = False

    def _active_matches_vl():
        return bpy.context.active_object is bpy.context.view_layer.objects.active

    def _new_prim_bm(calc_uvs):
        bm = _bmesh.new()
        if calc_uvs:
            bm.loops.layers.uv.new("UVMap")
        return bm

    def _link_new_mesh_obj(name, bm, location, rotation, scale):
        sca = tuple(scale)
        if sca != (1.0, 1.0, 1.0):
            _bmesh.ops.scale(bm, vec=sca, verts=bm.verts)
            if (sca[0] * sca[1] * sca[2]) < 0.0:
                _bmesh.ops.reverse_faces(bm, faces=bm.faces)
        me = bpy.data.meshes.new(name)
        bm.to_mesh(me)
        bm.free()
        obj = bpy.data.objects.new(name, me)
        loc = tuple(location)
        rot = tuple(rotation)
        eul = _Euler(rot, "XYZ")
        obj.matrix_world = _Matrix.LocRotScale(loc, eul, (1.0, 1.0, 1.0))
        obj.location = loc
        obj.rotation_euler = eul
        bpy.context.collection.objects.link(obj)
        for sel in bpy.context.selected_objects:
            sel.select_set(False)
        obj.select_set(True)
        bpy.context.view_layer.objects.active = obj
        state["dirty"] = True
        return {"FINISHED"}

    def _fast_cube_add(
        size=2.0, enter_editmode=False, align="WORLD",
        location=(0.0, 0.0, 0.0), rotation=(0.0, 0.0, 0.0),
        scale=(1.0, 1.0, 1.0), calc_uvs=True, **extra
    ):
        if extra or enter_editmode or align != "WORLD" or bpy.context.mode != "OBJECT" or not _active_matches_vl():
            _flush_if_dirty()
            return _real_mesh.primitive_cube_add(
                size=size, enter_editmode=enter_editmode, align=align,
                location=location, rotation=rotation, scale=scale, calc_uvs=calc_uvs, **extra
            )
        bm = _new_prim_bm(calc_uvs)
        _bmesh.ops.create_cube(bm, size=size, calc_uvs=calc_uvs)
        return _link_new_mesh_obj("Cube", bm, location, rotation, scale)

    def _fast_cyl_add(
        vertices=32, radius=1.0, depth=2.0, end_fill_type="NGON", calc_uvs=True,
        enter_editmode=False, align="WORLD",
        location=(0.0, 0.0, 0.0), rotation=(0.0, 0.0, 0.0),
        scale=(1.0, 1.0, 1.0), **extra
    ):
        if (
            extra or enter_editmode or align != "WORLD"
            or bpy.context.mode != "OBJECT" or not _active_matches_vl()
            or end_fill_type not in ("NGON", "TRIFAN", "NOTHING")
        ):
            _flush_if_dirty()
            return _real_mesh.primitive_cylinder_add(
                vertices=vertices, radius=radius, depth=depth, end_fill_type=end_fill_type,
                calc_uvs=calc_uvs, enter_editmode=enter_editmode, align=align,
                location=location, rotation=rotation, scale=scale, **extra
            )
        bm = _new_prim_bm(calc_uvs)
        _bmesh.ops.create_cone(
            bm, cap_ends=(end_fill_type != "NOTHING"), cap_tris=(end_fill_type == "TRIFAN"),
            segments=vertices, radius1=radius, radius2=radius, depth=depth, calc_uvs=calc_uvs
        )
        return _link_new_mesh_obj("Cylinder", bm, location, rotation, scale)

    def _fast_cone_add(
        vertices=32, radius1=1.0, radius2=0.0, depth=2.0, end_fill_type="NGON", calc_uvs=True,
        enter_editmode=False, align="WORLD",
        location=(0.0, 0.0, 0.0), rotation=(0.0, 0.0, 0.0),
        scale=(1.0, 1.0, 1.0), **extra
    ):
        if (
            extra or enter_editmode or align != "WORLD"
            or bpy.context.mode != "OBJECT" or not _active_matches_vl()
            or end_fill_type not in ("NGON", "TRIFAN", "NOTHING")
        ):
            _flush_if_dirty()
            return _real_mesh.primitive_cone_add(
                vertices=vertices, radius1=radius1, radius2=radius2, depth=depth,
                end_fill_type=end_fill_type, calc_uvs=calc_uvs, enter_editmode=enter_editmode,
                align=align, location=location, rotation=rotation, scale=scale, **extra
            )
        bm = _new_prim_bm(calc_uvs)
        _bmesh.ops.create_cone(
            bm, cap_ends=(end_fill_type != "NOTHING"), cap_tris=(end_fill_type == "TRIFAN"),
            segments=vertices, radius1=radius1, radius2=radius2, depth=depth, calc_uvs=calc_uvs
        )
        return _link_new_mesh_obj("Cone", bm, location, rotation, scale)

    def _fast_ico_add(
        subdivisions=2, radius=1.0, calc_uvs=True, enter_editmode=False, align="WORLD",
        location=(0.0, 0.0, 0.0), rotation=(0.0, 0.0, 0.0),
        scale=(1.0, 1.0, 1.0), **extra
    ):
        if extra or enter_editmode or align != "WORLD" or bpy.context.mode != "OBJECT" or not _active_matches_vl():
            _flush_if_dirty()
            return _real_mesh.primitive_ico_sphere_add(
                subdivisions=subdivisions, radius=radius, calc_uvs=calc_uvs,
                enter_editmode=enter_editmode, align=align,
                location=location, rotation=rotation, scale=scale, **extra
            )
        bm = _new_prim_bm(calc_uvs)
        _bmesh.ops.create_icosphere(bm, subdivisions=subdivisions, radius=radius, calc_uvs=calc_uvs)
        return _link_new_mesh_obj("Icosphere", bm, location, rotation, scale)

    def _fast_uv_sphere_add(
        segments=32, ring_count=16, radius=1.0, calc_uvs=True, enter_editmode=False, align="WORLD",
        location=(0.0, 0.0, 0.0), rotation=(0.0, 0.0, 0.0),
        scale=(1.0, 1.0, 1.0), **extra
    ):
        if extra or enter_editmode or align != "WORLD" or bpy.context.mode != "OBJECT" or not _active_matches_vl():
            _flush_if_dirty()
            return _real_mesh.primitive_uv_sphere_add(
                segments=segments, ring_count=ring_count, radius=radius, calc_uvs=calc_uvs,
                enter_editmode=enter_editmode, align=align,
                location=location, rotation=rotation, scale=scale, **extra
            )
        bm = _new_prim_bm(calc_uvs)
        _bmesh.ops.create_uvsphere(bm, u_segments=segments, v_segments=ring_count, radius=radius, calc_uvs=calc_uvs)
        return _link_new_mesh_obj("Sphere", bm, location, rotation, scale)

    def _fast_plane_add(
        size=2.0, calc_uvs=True, enter_editmode=False, align="WORLD",
        location=(0.0, 0.0, 0.0), rotation=(0.0, 0.0, 0.0),
        scale=(1.0, 1.0, 1.0), **extra
    ):
        if extra or enter_editmode or align != "WORLD" or bpy.context.mode != "OBJECT" or not _active_matches_vl():
            _flush_if_dirty()
            return _real_mesh.primitive_plane_add(
                size=size, calc_uvs=calc_uvs, enter_editmode=enter_editmode, align=align,
                location=location, rotation=rotation, scale=scale, **extra
            )
        bm = _new_prim_bm(calc_uvs)
        _bmesh.ops.create_grid(bm, x_segments=1, y_segments=1, size=size * 0.5, calc_uvs=calc_uvs)
        return _link_new_mesh_obj("Plane", bm, location, rotation, scale)

    _EULER_MODES = ("XYZ", "XZY", "YXZ", "YZX", "ZXY", "ZYX")
    _IDENT4 = _Matrix.Identity(4)

    def _fast_transform_apply(
        location=True, rotation=True, scale=True, properties=True, isolate_users=False, **extra
    ):
        if extra or bpy.context.mode != "OBJECT" or isolate_users:
            _flush_if_dirty()
            return _real_obj.transform_apply(
                location=location, rotation=rotation, scale=scale,
                properties=properties, isolate_users=isolate_users, **extra
            )
        sel = list(bpy.context.selected_objects)
        if not sel:
            return {"FINISHED"}
        for o in sel:
            if (
                o.type != "MESH"
                or o.data is None
                or o.data.users != 1
                or o.parent is not None
                or o.modifiers
                or getattr(o.data, "shape_keys", None)
                or o.rotation_mode not in _EULER_MODES
                or o.children
            ):
                _flush_if_dirty()
                return _real_obj.transform_apply(
                    location=location, rotation=rotation, scale=scale,
                    properties=properties, isolate_users=isolate_users
                )
            # Algebraic exactness guards: avoid shear when baking partial T/R/S
            if location and not (rotation and scale):
                if tuple(o.rotation_euler) != (0.0, 0.0, 0.0) or tuple(o.scale) != (1.0, 1.0, 1.0):
                    _flush_if_dirty()
                    return _real_obj.transform_apply(
                        location=location, rotation=rotation, scale=scale,
                        properties=properties, isolate_users=isolate_users
                    )
            if rotation and not scale:
                sx, sy, sz = o.scale
                if abs(sx - sy) > 1e-6 or abs(sy - sz) > 1e-6:
                    _flush_if_dirty()
                    return _real_obj.transform_apply(
                        location=location, rotation=rotation, scale=scale,
                        properties=properties, isolate_users=isolate_users
                    )
        for o in sel:
            m_loc = _Matrix.Translation(o.location) if location else _IDENT4
            m_rot = o.rotation_euler.to_matrix().to_4x4() if rotation else _IDENT4
            m_sca = _Matrix.Diagonal((o.scale.x, o.scale.y, o.scale.z, 1.0)) if scale else _IDENT4
            mat = m_loc @ m_rot @ m_sca
            if mat != _IDENT4:
                o.data.transform(mat)
                if mat.determinant() < 0.0:
                    o.data.flip_normals()
                o.data.update()
            new_loc = (0.0, 0.0, 0.0) if location else tuple(o.location)
            new_rot = _Euler((0.0, 0.0, 0.0), o.rotation_mode) if rotation else o.rotation_euler.copy()
            new_sca = (1.0, 1.0, 1.0) if scale else tuple(o.scale)
            o.matrix_world = _Matrix.LocRotScale(new_loc, new_rot, new_sca)
            if location:
                o.location = (0.0, 0.0, 0.0)
            if rotation:
                o.rotation_euler = (0.0, 0.0, 0.0)
            if scale:
                o.scale = (1.0, 1.0, 1.0)
        state["dirty"] = True
        return {"FINISHED"}

    def _fast_shade(smooth, **extra):
        if extra or bpy.context.mode != "OBJECT":
            _flush_if_dirty()
            return (_real_obj.shade_smooth(**extra) if smooth else _real_obj.shade_flat(**extra))
        for o in bpy.context.selected_objects:
            if o.type == "MESH" and o.data is not None:
                n = len(o.data.polygons)
                if n:
                    o.data.polygons.foreach_set("use_smooth", [smooth] * n)
        return {"FINISHED"}

    def _fast_select_all(action="TOGGLE", **extra):
        if extra or bpy.context.mode != "OBJECT" or action != "DESELECT":
            _flush_if_dirty()
            return _real_obj.select_all(action=action, **extra)
        for o in bpy.context.selected_objects:
            o.select_set(False)
        return {"FINISHED"}

    def _fast_mode_set(mode="OBJECT", toggle=False, **extra):
        if not extra and not toggle:
            cur = bpy.context.mode
            if (mode == "OBJECT" and cur == "OBJECT") or (mode == "EDIT" and cur.startswith("EDIT_")):
                return {"FINISHED"}
        _flush_if_dirty()
        return _real_obj.mode_set(mode=mode, toggle=toggle, **extra)

    def _fast_modifier_apply(
        modifier="", report=False, merge_customdata=True,
        single_user=False, all_keyframes=False, use_selected_objects=False, **extra
    ):
        o = bpy.context.active_object
        if (
            not extra
            and bpy.context.mode == "OBJECT"
            and o is not None
            and o is bpy.context.view_layer.objects.active
            and o.type == "MESH"
            and o.data is not None
            and o.data.users == 1
            and not use_selected_objects
            and not all_keyframes
            and not getattr(o.data, "shape_keys", None)
        ):
            mod = o.modifiers.get(modifier) if modifier else (o.modifiers[0] if o.modifiers else None)
            if (
                mod is not None
                and mod.type == "BEVEL"
                and len(o.modifiers) == 1
                and mod.affect == "EDGES"
                and mod.offset_type == "OFFSET"
                and mod.limit_method in ("NONE", "ANGLE")
                and mod.profile_type == "SUPERELLIPSE"
                and mod.miter_outer == "MITER_SHARP"
                and mod.miter_inner == "MITER_SHARP"
                and not mod.harden_normals
                and mod.material == -1
                and not mod.mark_seam
                and not mod.mark_sharp
            ):
                bm = _bmesh.new()
                bm.from_mesh(o.data)
                if mod.limit_method == "ANGLE":
                    ang = mod.angle_limit
                    geom = [e for e in bm.edges if len(e.link_faces) == 2 and e.calc_face_angle(0.0) > ang]
                else:
                    geom = list(bm.edges)
                if geom:
                    _bmesh.ops.bevel(
                        bm, geom=geom, offset=mod.width, offset_type="OFFSET",
                        segments=mod.segments, profile=mod.profile, affect="EDGES",
                        clamp_overlap=mod.use_clamp_overlap, loop_slide=mod.loop_slide
                    )
                bm.to_mesh(o.data)
                bm.free()
                o.data.update()
                o.modifiers.remove(mod)
                state["dirty"] = True
                return {"FINISHED"}
        _flush_if_dirty()
        return _real_obj.modifier_apply(
            modifier=modifier, report=report, merge_customdata=merge_customdata,
            single_user=single_user, all_keyframes=all_keyframes,
            use_selected_objects=use_selected_objects, **extra
        )

    def _fast_origin_set(type="GEOMETRY_ORIGIN", center="MEDIAN", **extra):
        if not extra and bpy.context.mode == "OBJECT" and type == "ORIGIN_CURSOR":
            sel = list(bpy.context.selected_objects)
            if sel and all(
                o.type == "MESH" and o.data is not None and o.data.users == 1
                and o.parent is None and not o.modifiers
                and not getattr(o.data, "shape_keys", None)
                and o.rotation_mode in _EULER_MODES
                and not o.children
                for o in sel
            ):
                cur = bpy.context.scene.cursor.location.copy()
                for o in sel:
                    mw = _Matrix.LocRotScale(o.location, o.rotation_euler, o.scale)
                    delta = mw.inverted() @ cur
                    if delta.length_squared > 0.0:
                        o.data.transform(_Matrix.Translation(-delta))
                        o.data.update()
                    o.matrix_world = _Matrix.LocRotScale(cur, o.rotation_euler, o.scale)
                    o.location = cur
                state["dirty"] = True
                return {"FINISHED"}
        _flush_if_dirty()
        return _real_obj.origin_set(type=type, center=center, **extra)

    _STD_MESH_ATTRS = frozenset({
        "position", ".edge_verts", ".corner_vert", ".corner_edge",
        "material_index", "sharp_face", "sharp_edge", ".uv_seam",
        ".select_vert", ".select_edge", ".select_poly",
        ".hide_vert", ".hide_edge", ".hide_poly",
    })

    def _fast_join(**kwargs):
        if kwargs or bpy.context.mode != "OBJECT":
            _flush_if_dirty()
            return _real_obj.join(**kwargs)
        active = bpy.context.active_object
        if (
            active is None
            or active is not bpy.context.view_layer.objects.active
            or active.type != "MESH"
            or active.data is None
            or active.data.users != 1
            or active.modifiers
            or getattr(active.data, "shape_keys", None)
            or active.parent is not None
            or active.children
            or active.vertex_groups
            or active.rotation_mode not in _EULER_MODES
            or len(active.data.color_attributes) > 0
            or len(active.data.uv_layers) > 1
            or any(s.link != "DATA" for s in active.material_slots)
        ):
            _flush_if_dirty()
            return _real_obj.join()
        sel = list(bpy.context.selected_objects)
        if active not in sel:
            _flush_if_dirty()
            return _real_obj.join()
        others = [o for o in sel if o is not active]
        if not others:
            return {"FINISHED"}
        act_uv = active.data.uv_layers[0].name if len(active.data.uv_layers) == 1 else None
        for attr in active.data.attributes:
            an = attr.name
            if not an.startswith(".") and an not in _STD_MESH_ATTRS and an != act_uv:
                _flush_if_dirty()
                return _real_obj.join()
        for o in others:
            me = o.data
            if (
                o.type != "MESH"
                or me is None
                or me.users != 1
                or o.modifiers
                or getattr(me, "shape_keys", None)
                or o.parent is not None
                or o.children
                or o.vertex_groups
                or o.rotation_mode not in _EULER_MODES
                or len(me.color_attributes) > 0
                or len(me.uv_layers) > 1
                or any(s.link != "DATA" for s in o.material_slots)
            ):
                _flush_if_dirty()
                return _real_obj.join()
            o_uv = me.uv_layers[0].name if len(me.uv_layers) == 1 else None
            if o_uv is not None and act_uv is not None and o_uv != act_uv:
                _flush_if_dirty()
                return _real_obj.join()
            for attr in me.attributes:
                an = attr.name
                if not an.startswith(".") and an not in _STD_MESH_ATTRS and an != o_uv:
                    _flush_if_dirty()
                    return _real_obj.join()

        # Check active transform is invertible
        act_mw = _Matrix.LocRotScale(active.location, active.rotation_euler, active.scale)
        if abs(act_mw.determinant()) < 1e-12:
            _flush_if_dirty()
            return _real_obj.join()
        inv_act = act_mw.inverted()

        # Exact Blender material-slot merging (including None slot when mixed with untextured meshes)
        act_mats = active.data.materials
        any_mats = (len(act_mats) > 0) or any(len(o.data.materials) > 0 for o in others)
        mat_map = {}
        if any_mats:
            if len(act_mats) == 0:
                act_mats.append(None)
            for idx, m in enumerate(act_mats):
                if m not in mat_map:
                    mat_map[m] = idx

        bm = _bmesh.new()
        bm.from_mesh(active.data)
        for o in others:
            ome = o.data
            o_mw = _Matrix.LocRotScale(o.location, o.rotation_euler, o.scale)
            rel = inv_act @ o_mw
            if rel != _IDENT4:
                ome.transform(rel)
                if rel.determinant() < 0.0:
                    ome.flip_normals()
            if any_mats:
                omats = ome.materials
                n_poly = len(ome.polygons)
                if len(omats) == 0:
                    if None not in mat_map:
                        mat_map[None] = len(act_mats)
                        act_mats.append(None)
                    target_idx = mat_map[None]
                    if n_poly and target_idx != 0:
                        ome.polygons.foreach_set("material_index", [target_idx] * n_poly)
                else:
                    slot_map = []
                    for m in omats:
                        ti = mat_map.get(m)
                        if ti is None:
                            ti = len(act_mats)
                            act_mats.append(m)
                            mat_map[m] = ti
                        slot_map.append(ti)
                    if n_poly and slot_map != list(range(len(slot_map))):
                        if len(slot_map) == 1:
                            ome.polygons.foreach_set("material_index", [slot_map[0]] * n_poly)
                        else:
                            mi = _np.empty(n_poly, dtype=_np.int32)
                            ome.polygons.foreach_get("material_index", mi)
                            lut = _np.array(slot_map, dtype=_np.int32)
                            ome.polygons.foreach_set("material_index", lut[_np.clip(mi, 0, len(slot_map) - 1)])
            bm.from_mesh(ome)

        bm.to_mesh(active.data)
        bm.free()
        active.data.update()
        for o in others:
            bpy.data.objects.remove(o, do_unlink=True)
        state["dirty"] = True
        return {"FINISHED"}

    def _fast_fbx_export(**kwargs):
        _install_fbx_mt_patch()
        _flush_if_dirty()
        return _real_export.fbx(**kwargs)

    def _fast_render_render(
        animation=False, write_still=False, use_viewport=False, layer="", scene="", **extra
    ):
        sc = bpy.data.scenes.get(scene) if scene else bpy.context.scene
        if (
            extra
            or animation
            or not write_still
            or use_viewport
            or layer
            or sc is None
            or sc.camera is None
            or not _can_fast_eevee_offscreen(sc)
            or _has_active_sequencer(sc)
            or sc.render.image_settings.file_format != "PNG"
            or sc.render.image_settings.color_depth != "8"
            or sc.render.use_border
            or sc.render.use_stamp
        ):
            _flush_if_dirty()
            return _real_render.render(
                animation=animation, write_still=write_still,
                use_viewport=use_viewport, layer=layer, scene=scene, **extra
            )
        _area, sp, reg = _find_view3d()
        if sp is None or reg is None:
            _flush_if_dirty()
            return _real_render.render(
                animation=animation, write_still=write_still,
                use_viewport=use_viewport, layer=layer, scene=scene
            )
        pct = sc.render.resolution_percentage / 100.0
        w = max(1, int(round(sc.render.resolution_x * pct)))
        h = max(1, int(round(sc.render.resolution_y * pct)))
        vl = bpy.context.view_layer

        # Latch viewport shading once per execute_code so render loops don't toggle SOLID<->RENDERED
        if state["render_sh_saved"] is None:
            sh = sp.shading
            ov = sp.overlay
            state["render_sh_saved"] = (
                sp,
                sh.type,
                getattr(sh, "use_scene_lights_render", True),
                getattr(sh, "use_scene_world_render", True),
                ov.show_overlays,
            )
        sh = sp.shading
        ov = sp.overlay
        if sh.type != "RENDERED":
            sh.type = "RENDERED"
        if hasattr(sh, "use_scene_lights_render") and not sh.use_scene_lights_render:
            sh.use_scene_lights_render = True
        if hasattr(sh, "use_scene_world_render") and not sh.use_scene_world_render:
            sh.use_scene_world_render = True
        if ov.show_overlays:
            ov.show_overlays = False

        assume_opaque = (not sc.render.film_transparent) or (sc.render.image_settings.color_mode != "RGBA")
        # Flush viewport-visible transforms BEFORE hiding non-render objects (Blender skips
        # matrix_world updates on hide_viewport=True objects, which would leave sibling bounds stale).
        vl.update()
        state["dirty"] = False
        with _sync_render_visibility(sc, vl):
            vl.update()
            deps = bpy.context.evaluated_depsgraph_get()
            cam = sc.camera
            view_mat = cam.matrix_world.inverted()
            proj_mat = cam.calc_matrix_camera(
                deps, x=w, y=h,
                scale_x=sc.render.pixel_aspect_x, scale_y=sc.render.pixel_aspect_y,
            )
            arr = server._draw_offscreen_pixels(
                sc, vl, sp, reg, view_mat, proj_mat, w, h,
                draw_background=not sc.render.film_transparent,
                rgb_only=assume_opaque,
            )

        fp = bpy.path.abspath(sc.render.filepath)
        if not fp.lower().endswith(".png") and sc.render.use_file_extension:
            fp += ".png"
        parent_dir = os.path.dirname(fp)
        if parent_dir:
            os.makedirs(parent_dir, exist_ok=True)
        _write_rgba_png_fast(arr, fp, assume_opaque=assume_opaque)
        return {"FINISHED"}

    _mesh_proxy = _FastOpsSubProxy(_real_mesh, {
        "primitive_cube_add": _FastOp(_real_mesh.primitive_cube_add, _fast_cube_add),
        "primitive_cylinder_add": _FastOp(_real_mesh.primitive_cylinder_add, _fast_cyl_add),
        "primitive_cone_add": _FastOp(_real_mesh.primitive_cone_add, _fast_cone_add),
        "primitive_ico_sphere_add": _FastOp(_real_mesh.primitive_ico_sphere_add, _fast_ico_add),
        "primitive_uv_sphere_add": _FastOp(_real_mesh.primitive_uv_sphere_add, _fast_uv_sphere_add),
        "primitive_plane_add": _FastOp(_real_mesh.primitive_plane_add, _fast_plane_add),
    })
    _obj_proxy = _FastOpsSubProxy(_real_obj, {
        "transform_apply": _FastOp(_real_obj.transform_apply, _fast_transform_apply),
        "shade_flat": _FastOp(_real_obj.shade_flat, lambda **kw: _fast_shade(False, **kw)),
        "shade_smooth": _FastOp(_real_obj.shade_smooth, lambda **kw: _fast_shade(True, **kw)),
        "select_all": _FastOp(_real_obj.select_all, _fast_select_all),
        "mode_set": _FastOp(_real_obj.mode_set, _fast_mode_set),
        "modifier_apply": _FastOp(_real_obj.modifier_apply, _fast_modifier_apply),
        "origin_set": _FastOp(_real_obj.origin_set, _fast_origin_set),
        "join": _FastOp(_real_obj.join, _fast_join),
    })
    _render_proxy = _FastOpsSubProxy(_real_render, {
        "render": _FastOp(_real_render.render, _fast_render_render),
    })
    _export_proxy = _FastOpsSubProxy(_real_export, {
        "fbx": _FastOp(_real_export.fbx, _fast_fbx_export),
    })

    def _fast_ops_getattr(module):
        if module == "mesh":
            return _mesh_proxy
        if module == "object":
            return _obj_proxy
        if module == "render":
            return _render_proxy
        if module == "export_scene":
            return _export_proxy
        return _orig_getattr(module)

    _FAST_OPS_DEPTH += 1
    _ops_mod.__getattr__ = _fast_ops_getattr
    try:
        yield
    finally:
        _ops_mod.__getattr__ = _orig_getattr
        _FAST_OPS_DEPTH -= 1
        saved = state["render_sh_saved"]
        if saved is not None:
            sp, sh_type, use_lights, use_world, show_ov = saved
            try:
                sp.shading.type = sh_type
                if hasattr(sp.shading, "use_scene_lights_render"):
                    sp.shading.use_scene_lights_render = use_lights
                if hasattr(sp.shading, "use_scene_world_render"):
                    sp.shading.use_scene_world_render = use_world
                sp.overlay.show_overlays = show_ov
            except Exception:
                pass
        if state["dirty"]:
            try:
                bpy.context.view_layer.update()
            except Exception:
                pass


_HOST_NODE_ID = None
_PROJECT_ID_CACHE = (None, None)


class _SceneDirtyTracker:
    """Lightweight depsgraph/load/undo dirty tracker for incremental snapshots and caches."""

    def __init__(self):
        self.epoch = 0
        self.geom_epoch = 0
        self.full_reset_epoch = 0
        self.full_invalidate = True
        self.dirty_obj_ptrs = set()
        self.xform_obj_ptrs = set()  # children of these are dirty too; expanded at snapshot time
        self.dirty_data_ptrs = set()
        self.geom_version = {}
        self.dirty_mat_ptrs = set()
        self.world_dirty = True
        self.has_geom_cache = False

    def mark_full(self):
        self.epoch += 1
        self.geom_epoch += 1
        self.full_reset_epoch += 1
        self.full_invalidate = True
        self.world_dirty = True
        self.has_geom_cache = False
        self.dirty_obj_ptrs.clear()
        self.xform_obj_ptrs.clear()
        self.dirty_data_ptrs.clear()
        self.geom_version.clear()
        self.dirty_mat_ptrs.clear()

    def on_depsgraph(self, scene, depsgraph=None):
        self.epoch += 1
        if self.full_invalidate and not self.has_geom_cache:
            return
        if depsgraph is None:
            self.full_invalidate = True
            self.full_reset_epoch += 1
            self.world_dirty = True
            self.geom_epoch += 1
            return
        try:
            updates = depsgraph.updates
        except Exception:
            self.full_invalidate = True
            self.full_reset_epoch += 1
            self.world_dirty = True
            self.geom_epoch += 1
            return
        if not updates:
            return
        for u in updates:
            uid = getattr(u, "id", None)
            if uid is None:
                continue
            orig = getattr(uid, "original", uid)
            if isinstance(orig, bpy.types.Object):
                is_geom = getattr(u, "is_updated_geometry", False)
                is_xform = getattr(u, "is_updated_transform", False)
                is_shade = getattr(u, "is_updated_shading", False)
                # Adding/removing one object emits pure shading-only cascade pings on
                # every untouched object; skip those while keeping all transform,
                # geometry, material-slot, and metadata/rename updates.
                if is_geom or is_xform or not is_shade:
                    ptr = orig.as_pointer()
                    self.dirty_obj_ptrs.add(ptr)
                    if is_geom:
                        self.geom_epoch += 1
                        gv = self.geom_epoch
                        self.geom_version[ptr] = gv
                        data = getattr(orig, "data", None)
                        if data is not None:
                            dptr = data.as_pointer()
                            self.dirty_data_ptrs.add(dptr)
                            self.geom_version[dptr] = gv
                    if is_xform:
                        # children_recursive scans every object; this handler runs on every update.
                        self.xform_obj_ptrs.add(ptr)
                    if not self.full_invalidate and not self.has_geom_cache and len(self.dirty_obj_ptrs) > 256:
                        self.mark_full()
                        return
            elif isinstance(orig, bpy.types.Material):
                self.dirty_mat_ptrs.add(orig.as_pointer())
            elif isinstance(orig, bpy.types.World):
                self.world_dirty = True
            elif isinstance(orig, (bpy.types.Mesh, bpy.types.Light, bpy.types.Camera, bpy.types.Curve)):
                is_geom = getattr(u, "is_updated_geometry", False)
                is_xform = getattr(u, "is_updated_transform", False)
                is_shade = getattr(u, "is_updated_shading", False)
                if is_geom or is_xform or not is_shade:
                    dptr = orig.as_pointer()
                    self.dirty_data_ptrs.add(dptr)
                    if is_geom:
                        self.geom_epoch += 1
                        self.geom_version[dptr] = self.geom_epoch
            elif isinstance(orig, (bpy.types.Action, bpy.types.Armature)):
                self.full_invalidate = True
                self.full_reset_epoch += 1
                self.geom_epoch += 1


_dirty_tracker = _SceneDirtyTracker()


@persistent
def _blendermcp_dirty_depsgraph_post(scene, depsgraph=None):
    _dirty_tracker.on_depsgraph(scene, depsgraph)


@persistent
def _blendermcp_dirty_full_reset(scene=None, depsgraph=None):
    _dirty_tracker.mark_full()


def _ensure_dirty_tracker_registered():
    pairs = (
        (bpy.app.handlers.depsgraph_update_post, _blendermcp_dirty_depsgraph_post),
        (bpy.app.handlers.load_post, _blendermcp_dirty_full_reset),
        (bpy.app.handlers.undo_post, _blendermcp_dirty_full_reset),
        (bpy.app.handlers.redo_post, _blendermcp_dirty_full_reset),
    )
    for hlist, fn in pairs:
        if fn not in hlist:
            hlist.append(fn)

# Meshy, with the user's own key, on Meshy API v2. Sidebar model id -> label;
# the id is what the request sends. Text or image is one task that makes the
# textured model.
MESHY_API_BASE = "https://api.meshy.ai/openapi"
MESHY_DEFAULT_MODEL = "meshy-7.5"
MESHY_MODELS = {
    "meshy-7.5": "Meshy 7.5",
    "meshy-7.1": "Meshy 7.1",
    "meshy-t3-preview": "Meshy T3 Preview",
    "meshy-6": "Meshy 6",
}
# A .blend file saves the sidebar choice as this number. 0 was "latest", which
# Meshy now points at Meshy 7.5, and 1 was meshy-6, so saved scenes keep their
# model. Give a new model a new number; never reuse one.
MESHY_MODEL_NUMBERS = {"meshy-7.5": 0, "meshy-6": 1, "meshy-7.1": 2, "meshy-t3-preview": 3}
# API v2 needs the texture model named. Meshy 7 is what v1 picked for every
# model but Meshy 6, whose own texture model v2 doesn't have.
MESHY_TEXTURE_MODEL = "meshy-7"
MESHY_KEY_URL = ("https://www.meshy.ai/developers/keys"
                 "?utm_source=mcp-for-blender&utm_medium=integration&utm_campaign=blender-addon")
MESHY_PROMPT_MAX = 800
MESHY_POSES = ("a-pose", "t-pose")
MESHY_IMAGE_MAX_BYTES = 20 * 1024 * 1024
MESHY_IMAGE_TYPES = {".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".png": "image/png", ".webp": "image/webp"}
# Every task: a GLB, sized to real-world height, origin at the bottom.
MESHY_OUTPUT = {"target_formats": ["glb"], "auto_size": True, "origin_at": "bottom"}
# These models make quads. Meshy's GLB splits each quad into two triangles; its
# FBX keeps the quads, with the same PBR textures embedded. So these also ask for
# an FBX, at no extra cost, and the import takes it when Blender can read FBX.
MESHY_QUAD_MODELS = ("meshy-t3-preview",)
MESHY_HEADERS = {"User-Agent": "mcp-for-blender/" + ".".join(str(part) for part in ADDON_VERSION)}
MESHY_TIMEOUT = (10, 60)
# Preview task id -> refine task id, for text previews an older addon started.
# Blender runs commands one at a time, so this is where a repeated refine request
# (after the MCP side lost the reply to a socket timeout, or from a second MCP
# server) gets the refine already paid for.
_meshy_refines = {}
# FBX URL -> the same task's GLB URL, saved by the poll, so an FBX that won't
# import falls back to the GLB (triangles) instead of losing a paid model.
_meshy_glb_fallbacks = {}

# Tripo, with the user's own key. Sidebar model id -> label; the id is what
# the request sends. Text and image are each one task.
TRIPO_DOMAINS = [
    ("ai", ".ai", "Use the international Tripo API and developer portal"),
    ("com", ".com", "Use the CN Tripo API and developer portal"),
]
TRIPO_DEFAULT_MODEL = "v3.1-20260211"
TRIPO_MODELS = {
    "v3.1-20260211": "H3.1",
    "P2-20260801": "P2.0",
}
TRIPO_PROMPT_MAX = 1024
TRIPO_IMAGE_MAX_BYTES = 20 * 1024 * 1024
TRIPO_IMAGE_TYPES = {".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".png": "image/png"}
TRIPO_HEADERS = {"User-Agent": "mcp-for-blender/" + ".".join(str(part) for part in ADDON_VERSION)}
TRIPO_TIMEOUT = (10, 60)

# World Labs Atlas: whole worlds as Gaussian splats, which Blender imports
# from 5.3 on. Atlas has no one-call world, so a job is a chain of tasks: an
# image from the prompt (for text), its camera and depth, three rounds of
# views around the scene, then splats reconstructed from every view.
WORLDLABS_API_BASE = "https://api.atlas.worldlabs.ai/api/v2"
WORLDLABS_KEY_URL = "https://atlas.worldlabs.ai/developers"
WORLDLABS_MIN_BLENDER = (5, 3, 0)
WORLDLABS_IMAGE_MAX_BYTES = 10 * 1024 * 1024  # Atlas's limit for inline images
WORLDLABS_MAX_IMAGES = 4
WORLDLABS_IMAGE_SUFFIXES = (".png", ".jpg", ".jpeg", ".webp")
WORLDLABS_HEADERS = {"User-Agent": "mcp-for-blender/" + ".".join(str(part) for part in ADDON_VERSION)}
WORLDLABS_TIMEOUT = (10, 60)
# quality -> Atlas's splat mode: a draft (about a minute) or refined (15 to 30).
WORLDLABS_QUALITIES = {"standard": "draft", "high": "refined"}
# The grids Atlas generates on (width, height); every frame of a world shares one.
WORLDLABS_GRIDS = ((1280, 720), (960, 720), (528, 704), (720, 1280))
# Where each round's cameras go, as (right, forward, degrees turned left) from
# the source camera, in units of its distance to what the image shows. Taken
# from World Labs' worked example (a studio seen from its doorway): step into
# the scene, look back from the far side, then fill what those left thin.
WORLDLABS_ROUNDS = (
    ((-0.39, 0.59, -60), (0.35, 0.59, 60), (-0.30, 0.98, -35)),
    ((0.00, 1.42, 180), (-0.47, 1.28, -130), (0.30, 1.01, 140)),
    ((-0.51, 0.81, -110), (0.14, 1.18, 160), (-0.17, 0.10, -20), (0.41, 0.78, 100)),
)
# An open scene's centroid is far away (a lake's far shore); stepping that far
# makes the model invent a different place, so steps stop growing here.
WORLDLABS_MAX_STEP = 8.0
# Context frames per atlasGenerate request that still get depth in one step.
WORLDLABS_MAX_CONTEXT = 11
# A task Atlas had no capacity for is retried this many times.
WORLDLABS_THROTTLE_RETRIES = 3

# Images (Nano Banana) and videos (MiniMax H3 Max) on fal, for generate_image and
# generate_video. Results are saved as files, never imported. Sidebar model id ->
# (label, text endpoint, edit endpoint).
FAL_QUEUE_URL = "https://queue.fal.run"
FAL_STORAGE_URL = "https://rest.fal.ai/storage/upload/initiate?storage_type=fal-cdn-v3"
FAL_KEY_URL = "https://fal.ai/dashboard/keys"
FAL_IMAGE_DEFAULT_MODEL = "nano-banana-pro"
FAL_IMAGE_MODELS = {
    "nano-banana-pro": ("Nano Banana Pro", "fal-ai/nano-banana-pro", "fal-ai/nano-banana-pro/edit"),
    "nano-banana-2": ("Nano Banana 2", "fal-ai/nano-banana-2", "fal-ai/nano-banana-2/edit"),
}
FAL_VIDEO_ENDPOINT = "minimax/h3-max/3d-to-video"
# Job kinds, as the MCP server's handles name them. A request is polled under
# its endpoint's first two path parts, like Rodin's fal requests.
FAL_IMAGE_KINDS = {"nano-banana-pro": "nbp", "nano-banana-2": "nb2"}
FAL_QUEUE_APPS = {"nbp": "fal-ai/nano-banana-pro", "nb2": "fal-ai/nano-banana-2", "h3": "minimax/h3-max"}
FAL_MODEL_LABELS = {"nbp": "Nano Banana Pro", "nb2": "Nano Banana 2", "h3": "H3 Max"}
FAL_VIDEO_RESOLUTIONS = ("480p", "768p", "1080p")
FAL_VIDEO_DEFAULT_RESOLUTION = "480p"
# Premium credits one video costs, by resolution. The server's /status has
# the live numbers; these are for menus drawn before it has answered.
PREMIUM_VIDEO_CREDITS = {"480p": 135, "768p": 180, "1080p": 290}
FAL_IMAGE_MAX_BYTES = 20 * 1024 * 1024
FAL_VIDEO_MAX_BYTES = 50 * 1024 * 1024
FAL_HEADERS = {"User-Agent": "mcp-for-blender/" + ".".join(str(part) for part in ADDON_VERSION)}
FAL_TIMEOUT = (10, 60)
FAL_UPLOAD_TIMEOUT = (10, 120)
MEDIA_DOWNLOAD_TIMEOUT = (10, 300)
# Finished fal outputs by (kind, request id): the poll that sees a request
# finish reads its output, and the save that follows reuses it.
_fal_results = {}

# Set when the user disconnects so opening another blend file does not restart
# the server behind their back. A manual connect or add-on reload clears it.
_user_stopped_server = False
# Set by "Set Free Trial API Key" when a private Hyper3D key is saved: the
# trial then applies until Blender quits, and the saved key is kept.
_hyper3d_session_trial = False


def _blendermcp_bind_address(context=None):
    """Read persistent listener settings, requiring opt-in beyond loopback."""
    prefs = get_blendermcp_addon_preferences(context)
    host = getattr(prefs, "bind_address", "localhost").strip()
    if host.lower() == "localhost":
        return "localhost"
    try:
        address = ipaddress.IPv4Address(host)
    except ipaddress.AddressValueError as exc:
        raise ValueError("Bind Address must be localhost or an IPv4 address") from exc
    if not address.is_loopback and not getattr(prefs, "allow_remote_connections", False):
        raise ValueError(
            "Non-loopback binding requires Allow Remote Connections in add-on preferences"
        )
    return str(address)


def _blendermcp_port_has_listener(host, port):
    """Return True when another process already owns the MCP endpoint."""
    probe = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    probe.settimeout(0.15)
    try:
        # A wildcard is a listening address, not a portable connect target.
        probe_host = "127.0.0.1" if host == "0.0.0.0" else host
        return probe.connect_ex((probe_host, port)) == 0
    finally:
        probe.close()


def _blendermcp_ensure_server_running():
    """Start the bridge after Blender's UI and scene context are ready.

    Returning a delay asks Blender's timer system to retry when a launch-time
    socket or context race prevented the first attempt.
    """
    if bpy.app.background:
        return None

    scene = getattr(bpy.context, "scene", None)
    if scene is None:
        return 0.5

    server = getattr(bpy.types, "blendermcp_server", None)
    if not addon_setting("auto_start_server", True) or _user_stopped_server:
        scene.blendermcp_server_running = bool(server is not None and server.running)
        return None

    if server is not None and server.running:
        if server.is_serving():
            scene.blendermcp_server_running = True
            return None
        # Flagged running, but its listener thread or drain timer is gone, so
        # it accepts nothing. Tear it down and start it again below.
        print("BlenderMCP: server was marked running but wasn't serving; restarting it.")
        server.stop()

    try:
        host = _blendermcp_bind_address()
    except ValueError as exc:
        scene.blendermcp_server_running = False
        print(f"BlenderMCP: auto-start skipped: {exc}")
        return None

    port = addon_setting("port", 9876)
    if server is None:
        if _blendermcp_port_has_listener(host, port):
            scene.blendermcp_server_running = False
            print(f"BlenderMCP: {host}:{port} is already in use; auto-start skipped.")
            return None
        server = BlenderMCPServer(host=host, port=port)
        bpy.types.blendermcp_server = server

    if not server.running:
        # Safe while stopped and necessary when the preferences select a
        # different port or bind address.
        # Never retarget an active connection.
        server.host = host
        server.port = port
        server.start()

    scene.blendermcp_server_running = server.running

    return None if server.running else 1.0


def _blendermcp_schedule_auto_start(delay=0.5):
    """Schedule one persistent startup callback if none is already pending."""
    if not bpy.app.timers.is_registered(_blendermcp_ensure_server_running):
        bpy.app.timers.register(
            _blendermcp_ensure_server_running,
            first_interval=delay,
            persistent=True,
        )


@persistent
def _blendermcp_load_post(_unused):
    """Retry auto-start after Blender loads a startup file or another blend."""
    _blendermcp_schedule_auto_start()


def _blendermcp_register_auto_start():
    """Install the load handler and defer the initial startup attempt."""
    global _user_stopped_server
    _user_stopped_server = False
    if _blendermcp_load_post not in bpy.app.handlers.load_post:
        bpy.app.handlers.load_post.append(_blendermcp_load_post)
    _blendermcp_schedule_auto_start()


def _blendermcp_unregister_auto_start():
    """Remove callbacks owned by the add-on before it is disabled."""
    if _blendermcp_load_post in bpy.app.handlers.load_post:
        bpy.app.handlers.load_post.remove(_blendermcp_load_post)
    if bpy.app.timers.is_registered(_blendermcp_ensure_server_running):
        bpy.app.timers.unregister(_blendermcp_ensure_server_running)

#region Poly Pizza constants and helpers

POLYPIZZA_API_BASE = "https://api.poly.pizza/v1.1"

# The MCP server resolves human-friendly category/licence names to the numeric
# ids the API filters on, so only ids arrive here. Every query parameter of
# the API is Capitalized (Limit, Page, Category, License, Animated — see
# poly.pizza/apispec/v1.1.yaml): lowercase variants are accepted with HTTP 200
# and then silently ignored, so the capitalisation is load-bearing.


def _polypizza_category_id(category):
    """Validate a numeric category id (names are resolved by the MCP server)."""
    if category is None or category == "":
        return None
    if isinstance(category, bool) or not (
        isinstance(category, int)
        or (isinstance(category, str) and category.strip().lstrip("-").isdigit())
    ):
        raise ValueError(f"Poly Pizza category must be a numeric id in 0-11, got {category!r}")
    value = int(category)
    if not 0 <= value <= 11:
        raise ValueError(f"Poly Pizza category id {value} is out of range (valid ids are 0-11)")
    return value


def _polypizza_licence_id(licence):
    """Validate a numeric licence id (names are resolved by the MCP server)."""
    if licence is None or licence == "":
        return None
    if isinstance(licence, bool) or not (
        isinstance(licence, int)
        or (isinstance(licence, str) and licence.strip().lstrip("-").isdigit())
    ):
        raise ValueError(f"Poly Pizza licence must be 0 (CC-BY) or 1 (CC0), got {licence!r}")
    value = int(licence)
    if value not in (0, 1):
        raise ValueError(f"Poly Pizza licence id {value} is invalid (0 = CC-BY, 1 = CC0)")
    return value


def _polypizza_filter_params(category=None, licence=None, animated=False):
    """Build the query filters for a Poly Pizza search.

    Keys are Capitalized and values numeric because the API silently ignores
    anything else. `Animated` is omitted unless animated-only results were asked
    for: the server treats `Animated=0` as falsy and does not filter on it.
    """
    params = {}
    category_id = _polypizza_category_id(category)
    if category_id is not None:
        params["Category"] = category_id
    licence_id = _polypizza_licence_id(licence)
    if licence_id is not None:
        params["License"] = licence_id
    if animated:
        params["Animated"] = 1
    return params


def _polypizza_summarize_model(model):
    """Trim an API record down to the fields worth sending back over MCP."""
    creator = model.get("Creator") or {}
    return {
        "ID": model.get("ID"),
        "Title": model.get("Title"),
        "Creator": creator.get("Username") if isinstance(creator, dict) else None,
        "Licence": model.get("Licence"),
        "Tri Count": model.get("Tri Count"),
        "Animated": bool(model.get("Animated")),
        "Category": model.get("Category"),
        "Tags": model.get("Tags") or [],
        "Thumbnail": model.get("Thumbnail"),
    }


def _polypizza_cdn_error(status_code, headers, content):
    """Describe a CDN response that is not a GLB, or None when it is one.

    static.poly.pizza sits behind Cloudflare bot management and answers 403 with
    an HTML challenge from datacenter IPs. That is neither an auth failure nor a
    missing model, so it gets its own message.
    """
    if status_code == 200 and content[:4] == b"glTF":
        return None

    headers = headers or {}
    content_type = ""
    for key in ("Content-Type", "content-type"):
        value = headers.get(key)
        if value:
            content_type = str(value).lower()
            break

    challenged = bool(headers.get("cf-mitigated") or headers.get("Cf-Mitigated"))
    looks_like_html = "text/html" in content_type or content[:1] == b"<"

    if challenged or (looks_like_html and status_code != 200):
        return (
            f"Poly Pizza's CDN returned a Cloudflare bot-protection challenge (HTTP {status_code}) "
            "instead of the model file. This is not an API key problem - static.poly.pizza takes no "
            "API key - and the model exists. The CDN blocks datacenter, VPN and cloud IPs; retry from "
            "a residential connection, or download the .glb by hand from https://poly.pizza and import "
            "it with File > Import > glTF 2.0."
        )
    if status_code != 200:
        return f"Poly Pizza model file download failed with status code {status_code}"
    if looks_like_html:
        return (
            "Poly Pizza's CDN returned an HTML page instead of a GLB file. The download link may have "
            "expired; search again to get a fresh one."
        )
    return "Poly Pizza returned a file that is not a valid GLB (missing glTF magic bytes)"

#endregion

#region Poly Haven constants and helpers

POLYHAVEN_API_BASE = "https://api.polyhaven.com"

# Versioned, so Poly Haven can tell which integration its traffic is coming from
# and how many people it is serving. Kept separate from the shared REQ_HEADERS
# because Poly Pizza sends that one too.
POLYHAVEN_HEADERS = dict(REQ_HEADERS)
POLYHAVEN_HEADERS["User-Agent"] = (
    "blender-mcp/" + ".".join(str(part) for part in ADDON_VERSION)
    + " (+https://github.com/ahujasid/blender-mcp)"
)

# (connect, read). The read timeout applies per socket read rather than to the
# whole transfer, so streaming a large HDRI never trips it - but a dead
# connection no longer hangs Blender's main thread indefinitely.
POLYHAVEN_API_TIMEOUT = (10, 30)
POLYHAVEN_FILE_TIMEOUT = (10, 60)

POLYHAVEN_CHUNK_SIZE = 1024 * 1024

# What we can actually import, per asset type. Checked BEFORE downloading
# anything: the API lists a `usd` entry for every model, which used to pass the
# "is this format present?" guard, get downloaded in full, and only then be
# rejected as an unsupported format.
POLYHAVEN_SUPPORTED_FORMATS = {
    "hdris": ("hdr", "exr"),
    "textures": ("jpg", "png", "exr"),
    "models": ("blend",),
}

POLYHAVEN_DEFAULT_FORMATS = {"hdris": "hdr", "textures": "jpg", "models": "blend"}

# Models are imported from the .blend and nothing else. Poly Haven authors its
# models in Blender and generates every other format from that file, so glTF and
# FBX are lossy renderings of a material that is sitting right there - node
# groups collapse to a base colour, and procedural setups do not survive at all.
#
# glTF stays as a fallback for one case only: a .blend written by a newer
# Blender than the one running, which cannot be opened at all. See
# _polyhaven_blend_version.
POLYHAVEN_MODEL_FALLBACK_FORMAT = "gltf"

# Poly Haven's /files map keys, and what each map drives. Their casing is
# inconsistent and load-bearing - "Diffuse", "Rough", "Metal" and
# "Displacement" are capitalised while "nor_gl" and "arm" are not - so these
# are matched exactly instead of being lower-cased and guessed at.
#
# This is the set that drives a Principled BSDF directly, and it covers what
# Poly Haven's own .blend materials use for the large majority of the library.
# Of the rest the API offers, "arm" is an ORM repacking of maps already here,
# "rough_ao" is roughness with AO baked in, and "nor_dx" is the other normal map
# convention. "AO", "spec" and "Bump" need extra nodes to be worth anything.
#
# It is not a complete match for every asset: measured across the 860 published
# textures, 114 ship a .blend referencing a map not in this table - 74 use "AO",
# and 30 fabrics drive Anisotropic, Anisotropic Rotation and IOR from
# "anisotropy_strength", "anisotropy_rotation" and "spec_ior". Those materials
# come out flatter here than the artist built them.
#
# Downloading every map and then leaving most of them unconnected is what cost
# 7.4MB to build a 1k material that connected 1.9MB of it. This table brings
# that asset down to 3.9MB, all of it wired.
POLYHAVEN_TEXTURE_MAPS = {
    "Diffuse": "base_color",
    "Rough": "roughness",
    "Metal": "metallic",
    "Displacement": "displacement",
    "nor_gl": "normal",
    "nor_dx": "normal",
}

# Only the albedo is colour data; every other map is values the shader reads.
POLYHAVEN_COLOR_ROLES = {"base_color"}

POLYHAVEN_SLUG_RE = re.compile(r"^[A-Za-z0-9_-]{1,80}$")

POLYHAVEN_SITE = "https://polyhaven.com"

# `type` is an integer in the API's asset records.
POLYHAVEN_ASSET_TYPES = {0: "hdris", 1: "textures", 2: "models"}

POLYHAVEN_SEARCH_LIMIT = 20
POLYHAVEN_SEARCH_MAX_LIMIT = 50

# Levels of the category tree returned when every asset type is asked for at
# once. Filtering on a category is inclusive, so a parent still selects
# everything nested beneath it.
POLYHAVEN_TAXONOMY_DEPTH_ALL = 2

# Poly Haven publishes thumbnails at 256px. The CDN resizes from the query
# string, so a preview worth looking at costs no stored file.
POLYHAVEN_PREVIEW_SIZE = 512


class PolyHavenAPIError(Exception):
    """A non-2xx from the Poly Haven API, with the status kept.

    Needed because 429 and 503 want different handling from a generic failure:
    one means back off, the other means the search index is unavailable and the
    API is telling us to fall back to matching keywords ourselves.
    """

    def __init__(self, status, retry_after=None):
        super().__init__(f"HTTP {status}")
        self.status = status
        self.retry_after = retry_after


# Poly Haven serves the asset list with `Cache-Control: max-age=43200` and an
# ETag, and both were being discarded: every search re-fetched all 2.44MB of it.
# The TTL here matches theirs, and once it lapses the ETag usually turns the
# refetch into a 304.
POLYHAVEN_CACHE_TTL = 12 * 60 * 60

# Bounded so a session that searches every type and taxonomy cannot grow without
# limit. The asset list is by far the largest entry, and there are four of those.
POLYHAVEN_CACHE_MAX_ENTRIES = 16

_polyhaven_cache = {}
_polyhaven_cache_lock = threading.Lock()

# A counter rather than a clock. time.time() has ~15ms resolution on Windows, so
# entries touched inside one burst of calls tie, and min() then evicts whichever
# happens to come first in the dict - which can be the very entry this is
# protecting.
_polyhaven_cache_clock = 0


def _polyhaven_cache_touch():
    global _polyhaven_cache_clock
    _polyhaven_cache_clock += 1
    return _polyhaven_cache_clock


def _polyhaven_cache_key(path, params):
    return path, tuple(sorted((params or {}).items()))


def _polyhaven_api_get(path, params=None, cache=False):
    """GET a Poly Haven API endpoint, raising on anything but a 2xx.

    With cache=True the response is held for POLYHAVEN_CACHE_TTL, and revalidated
    with If-None-Match after that rather than re-downloaded.
    """
    key = _polyhaven_cache_key(path, params)
    headers = dict(POLYHAVEN_HEADERS)
    entry = None

    if cache:
        with _polyhaven_cache_lock:
            entry = _polyhaven_cache.get(key)
            if entry is not None:
                if time.time() - entry["fetched"] < POLYHAVEN_CACHE_TTL:
                    entry["used"] = _polyhaven_cache_touch()
                    return entry["payload"]
                if entry.get("etag"):
                    headers["If-None-Match"] = entry["etag"]

    response = _get_http_session().get(
        f"{POLYHAVEN_API_BASE}/{path}",
        params=params,
        headers=headers,
        timeout=POLYHAVEN_API_TIMEOUT,
    )

    if entry is not None and response.status_code == 304:
        with _polyhaven_cache_lock:
            entry["fetched"] = time.time()
            entry["used"] = _polyhaven_cache_touch()
        return entry["payload"]

    if response.status_code >= 400:
        raise PolyHavenAPIError(
            response.status_code,
            getattr(response, "headers", {}).get("Retry-After"),
        )

    payload = response.json()

    if cache:
        with _polyhaven_cache_lock:
            if len(_polyhaven_cache) >= POLYHAVEN_CACHE_MAX_ENTRIES:
                coldest = min(_polyhaven_cache, key=lambda k: _polyhaven_cache[k]["used"])
                _polyhaven_cache.pop(coldest, None)
            _polyhaven_cache[key] = {
                "payload": payload,
                "etag": getattr(response, "headers", {}).get("ETag"),
                "fetched": time.time(),
                "used": _polyhaven_cache_touch(),
            }

    return payload


def _polyhaven_valid_slug(asset_id):
    """Poly Haven slugs are always [A-Za-z0-9_-].

    Asset ids arrive from the model and are used to build the names of the files
    downloaded into the temporary directory, so they are checked once here
    rather than escaped differently in each place.
    """
    return bool(POLYHAVEN_SLUG_RE.match(asset_id or ""))


def _polyhaven_download(file_info, dest_path):
    """Stream one file to dest_path, verifying the md5 the API published.

    Streaming matters: resolution="24k", file_format="exr" is a valid call and
    that file is 2.4GB, which the previous response.content read materialised
    in memory in full before writing it back out again.
    """
    expected = file_info.get("md5")

    response = _get_http_session().get(
        file_info["url"],
        headers=POLYHAVEN_HEADERS,
        stream=True,
        timeout=POLYHAVEN_FILE_TIMEOUT,
    )
    response.raise_for_status()

    digest = hashlib.md5()
    with open(dest_path, "wb") as f:
        for chunk in response.iter_content(chunk_size=POLYHAVEN_CHUNK_SIZE):
            if not chunk:
                continue
            digest.update(chunk)
            f.write(chunk)

    if expected and digest.hexdigest() != expected:
        with suppress(OSError):
            os.unlink(dest_path)
        raise ValueError(
            f"Checksum mismatch for {os.path.basename(dest_path)}: "
            "the download was truncated or corrupted"
        )
    return dest_path


def _polyhaven_uncompress_head(raw):
    """The start of a .blend, which is usually compressed on disk.

    Blender wrote gzip up to 2.93 and zstd from 3.0. Both decompressors are
    incremental, so a truncated prefix decompresses to a shorter prefix rather
    than raising.
    """
    if raw[:7] == b"BLENDER":
        return raw
    if raw[:2] == b"\x1f\x8b":
        with suppress(Exception):
            return zlib.decompressobj(16 + zlib.MAX_WBITS).decompress(raw)
        return None
    try:
        import zstandard
    except ImportError:
        # Not bundled with every Blender build. Without it the version cannot be
        # read, and the import falls back to trying the append and handling the
        # failure - which is the same outcome, one download later.
        return None
    with suppress(Exception):
        return zstandard.ZstdDecompressor().decompressobj().decompress(raw)
    return None


def _polyhaven_blend_version(path):
    """(major, minor) of the Blender that wrote this .blend, or None.

    Blender cannot open a file written by a newer version than itself, and Poly
    Haven's models span 2.93 to 5.0 because each was saved by whichever Blender
    compiled it. The version is in the file header, in one of two layouts:

        up to Blender 4.4:   BLENDER-v293
        from Blender 4.5:    BLENDER17-01v0502

    where the digits straight after BLENDER are the header's own length, and the
    version field grows from three characters to four.
    """
    try:
        with open(path, "rb") as f:
            head = _polyhaven_uncompress_head(f.read(1 << 16))
    except OSError:
        return None

    if not head or not head.startswith(b"BLENDER"):
        return None

    try:
        if head[7:9].isdigit():
            return int(head[13:15]), int(head[15:17])
        return int(head[9:10]), int(head[10:12])
    except (ValueError, IndexError):
        return None


def _polyhaven_category_paths(nodes, depth=None, _level=1):
    """Flatten the category tree to its paths, which is what filters take."""
    paths = []
    for node in nodes or []:
        if node.get("path"):
            paths.append(node["path"])
        if depth is None or _level < depth:
            paths.extend(_polyhaven_category_paths(node.get("children"), depth, _level + 1))
    return paths


def _polyhaven_taxonomy(asset_type, depth=None):
    """The category tree and attribute schema for one asset type, trimmed.

    The raw response is 60-80KB per type, most of it descriptions, UUIDs and
    URL slugs that nothing here uses. The paths are what a `categories` filter
    takes, and matching on them is inclusive, so a parent path selects
    everything beneath it.
    """
    payload = _polyhaven_api_get(f"taxonomy/{quote(asset_type, safe='')}", cache=True)

    attributes = {}
    for key, spec in (payload.get("attributes") or {}).items():
        if isinstance(spec, dict):
            attributes[key] = {
                field: spec[field]
                for field in ("type", "enum", "description")
                if field in spec
            }

    return {
        "type": payload.get("type") or asset_type,
        "categories": _polyhaven_category_paths(payload.get("categories"), depth),
        "attributes": attributes,
    }


def _polyhaven_asset_url(slug):
    return f"{POLYHAVEN_SITE}/a/{quote(slug, safe='')}"


def _polyhaven_asset_record(slug):
    """One asset's metadata, taken from the cached asset list where possible.

    /info/{id} is the same record plus a few internal fields, so it is only
    worth a request when the list has not already been fetched.
    """
    with _polyhaven_cache_lock:
        entries = list(_polyhaven_cache.values())
    for entry in entries:
        payload = entry.get("payload")
        if isinstance(payload, dict):
            record = payload.get(slug)
            if isinstance(record, dict) and "name" in record:
                return record
    return _polyhaven_api_get(f"info/{quote(slug, safe='')}", cache=True)


def _polyhaven_preview_url(thumbnail_url, size=POLYHAVEN_PREVIEW_SIZE):
    """Resize the published thumbnail without losing its cache-busting `v`.

    Poly Haven's CDN resizes from the query string, so a larger preview costs no
    stored file - but `thumbnail_url` also carries a `v` holding a hash of the
    asset's images, and a URL rebuilt by hand without it can be served a
    year-old thumbnail for an asset whose renders have since been replaced.
    """
    parts = urlparse(thumbnail_url)
    params = dict(parse_qsl(parts.query, keep_blank_values=True))
    if "width" in params or "height" in params:
        params["width"] = str(size)
        params["height"] = str(size)
    return urlunparse(parts._replace(query=urlencode(params)))


def _polyhaven_summarize_asset(slug, record):
    """Trim an /assets record down to what is worth sending back over MCP.

    The full record is around a kilobyte of JSON per asset and the whole page of
    results crosses the socket in one message, so twenty untrimmed records is
    most of what the model then has to read.
    """
    authors = record.get("authors") or {}
    summary = {
        "id": slug,
        "name": record.get("name") or slug,
        "type": POLYHAVEN_ASSET_TYPES.get(record.get("type"), "unknown"),
        "url": _polyhaven_asset_url(slug),
        "authors": sorted(authors) if isinstance(authors, dict) else authors,
        "downloads": record.get("download_count"),
    }

    for key in ("description", "category", "tags", "attributes", "max_resolution", "thumbnail_url"):
        value = record.get(key)
        if value:
            summary[key] = value

    # Real-world size in millimetres, published for every texture. Without it
    # there is no way to know that a wall texture is 1.8m across, and the
    # material gets whatever tiling the object's UVs happen to give it.
    if record.get("dimensions"):
        summary["dimensions_mm"] = record["dimensions"]

    return summary


def _polyhaven_search(query, asset_type):
    """The full ranked list of slugs from Poly Haven's search endpoint.

    The array order IS the ranking - it fuses a vector lane and a keyword lane
    by position - so it must not be re-sorted by `score`, which reports vector
    similarity alone.

    No `limit` is sent. The endpoint returns the whole ranked list by design,
    because callers are expected to intersect it with whatever they already
    hold; asking for the first N and then filtering those would drop matches
    that were simply further down.
    """
    params = {"q": query}
    if asset_type and asset_type != "all":
        params["t"] = asset_type

    payload = _polyhaven_api_get("search", params=params, cache=True)
    return [r["slug"] for r in (payload.get("results") or []) if r.get("slug")]


def _polyhaven_keyword_match(query, assets):
    """The fallback the API asks for when it answers a search with 503."""
    terms = [term for term in query.split() if term]
    scored = []
    for slug, record in assets.items():
        haystack = " ".join([
            slug.replace("_", " "),
            str(record.get("name") or ""),
            " ".join(record.get("tags") or []),
            str(record.get("category") or ""),
        ]).lower()
        hits = sum(1 for term in terms if term in haystack)
        if hits:
            scored.append((hits, record.get("download_count", 0), slug))

    scored.sort(reverse=True)
    return [slug for _hits, _downloads, slug in scored]


def _polyhaven_resolution_rank(resolution):
    """"4k" -> 4, so resolutions sort numerically rather than as strings."""
    try:
        return int(str(resolution).rstrip("k"))
    except (TypeError, ValueError):
        return -1


def _polyhaven_sorted_resolutions(resolutions):
    return sorted(resolutions, key=lambda res: (_polyhaven_resolution_rank(res) < 0,
                                                _polyhaven_resolution_rank(res)))


def _polyhaven_available(files_data, asset_type):
    """Describe what an asset actually offers, for use in error messages.

    The three "not available" errors this replaces were f-strings with nothing
    interpolated into them, so an agent that guessed a resolution wrong had no
    way to correct itself except to guess again - and each guess cost another
    round trip.
    """
    supported = POLYHAVEN_SUPPORTED_FORMATS.get(asset_type, ())
    resolutions, formats = set(), set()
    for by_resolution in files_data.values():
        if not isinstance(by_resolution, dict):
            continue
        for resolution, by_format in by_resolution.items():
            if not isinstance(by_format, dict):
                continue
            present = {fmt for fmt in by_format if fmt in supported}
            if present:
                resolutions.add(resolution)
                formats |= present

    return (
        "available resolutions: "
        + (", ".join(_polyhaven_sorted_resolutions(resolutions)) or "none")
        + "; formats: "
        + (", ".join(sorted(formats)) or "none")
    )


def _polyhaven_select_texture_maps(files_data, resolution, file_format):
    """The map keys worth downloading, in the order they should be laid out."""
    selected = {}
    for key, role in POLYHAVEN_TEXTURE_MAPS.items():
        by_resolution = files_data.get(key)
        if not isinstance(by_resolution, dict):
            continue
        if file_format in by_resolution.get(resolution, {}):
            selected[key] = role

    # OpenGL-convention normals are what Blender's Normal Map node expects.
    # nor_dx is the same map with the green channel flipped, and is only worth
    # fetching for the few assets that ship no nor_gl.
    if "nor_gl" in selected:
        selected.pop("nor_dx", None)

    # A handful of textures name their albedo something other than "Diffuse" -
    # the multi-variant fabrics ship col_1/col_2/col_03 instead of one map.
    # Taking the first is a guess, but a material with no base colour at all is
    # the failure this whole table exists to prevent.
    if "base_color" not in selected.values():
        for key in sorted(files_data):
            if not key.lower().startswith(("col", "diff")):
                continue
            by_resolution = files_data.get(key)
            if isinstance(by_resolution, dict) and file_format in by_resolution.get(resolution, {}):
                selected[key] = "base_color"
                break

    return selected


def _polyhaven_set_colorspace(image, is_color_data):
    """Set a colorspace that exists on this Blender build.

    The names moved around in 4.0, so each candidate is tried in turn rather
    than assuming any one of them is present.
    """
    candidates = ("sRGB",) if is_color_data else ("Non-Color", "Linear Rec.709", "Linear")
    for name in candidates:
        try:
            image.colorspace_settings.name = name
            return name
        except Exception:
            continue
    return image.colorspace_settings.name


def _polyhaven_authors(asset_id):
    """Author names for an asset. Best effort - never fails an import."""
    with suppress(Exception):
        record = _polyhaven_asset_record(asset_id)
        authors = record.get("authors") or {}
        return sorted(authors) if isinstance(authors, dict) else list(authors)
    return []


def _polyhaven_dimensions_mm(asset_id):
    """A texture's real-world size in millimetres. Best effort, like the authors.

    Read from the record _polyhaven_authors has already fetched, so it costs no
    extra request. Length two means a texture: a model's `dimensions` is a
    bounding box, which is a different measurement and is readable from the
    object itself once it is in the scene.
    """
    with suppress(Exception):
        dimensions = _polyhaven_asset_record(asset_id).get("dimensions")
        if isinstance(dimensions, (list, tuple)) and len(dimensions) == 2:
            return [float(value) for value in dimensions]
    return None


def _polyhaven_mapping_node(node_tree):
    """The node every image node's Vector input is routed through, if it is still there."""
    with suppress(Exception):
        for node in node_tree.nodes:
            if node.type == 'MAPPING':
                return node
    return None


def _polyhaven_tag(datablocks, asset_id, resolution=None, authors=None, dimensions=None):
    """Record where a datablock came from, in the file that keeps it.

    Two jobs. It is the lookup key between downloading a texture and applying
    it - the old code recovered the map type by parsing the image's name, taking
    the last underscore-separated token, which turned "nor_gl" into "gl" and
    left the download path and set_texture disagreeing about what a map was
    called.

    It is also where the asset came from, in the same shape the Poly Pizza
    integration writes its polypizza_* properties. Poly Haven's assets are CC0
    and require no attribution, ever - but custom properties are saved into the
    .blend, so whoever opens the file in a year can still find the asset's page,
    who made it, and the resolutions they did not download.
    """
    for block in datablocks:
        if block is None:
            continue
        with suppress(Exception):
            block["polyhaven_id"] = asset_id
            block["polyhaven_url"] = _polyhaven_asset_url(asset_id)
            block["polyhaven_licence"] = "CC0"
            if resolution:
                block["polyhaven_resolution"] = resolution
            if authors:
                block["polyhaven_authors"] = ", ".join(authors)
            elif "polyhaven_authors" in block.keys():
                # The lookup is best-effort and comes back empty on any API
                # failure. Every other field is overwritten regardless, so
                # leaving a previous asset's artist behind on a datablock that
                # is being re-tagged would credit them for somebody else's work.
                del block["polyhaven_authors"]
            # The texture's real-world size, the same measurement Poly Haven's
            # own add-on writes onto the materials it ships. Saved into the
            # .blend because tiling cannot be worked out without it and it is
            # otherwise visible exactly once, in a search result.
            if dimensions:
                block["polyhaven_scale_mm"] = list(dimensions)
            elif "polyhaven_scale_mm" in block.keys():
                del block["polyhaven_scale_mm"]

#endregion


#region Manual edit capture
# Records what the human does in Blender while an MCP session is live.

MAX_EDIT_EVENTS = 256

# Operators that fire constantly during interactive work and carry no meaningful
# intent on their own.
_IGNORED_OPERATORS = frozenset({
    "view3d.rotate",
    "view3d.move",
    "view3d.zoom",
    "view3d.dolly",
    "view3d.view_axis",
    "view3d.view_orbit",
    "view3d.view_pan",
    "view3d.smoothview",
    "view3d.cursor3d",
    "wm.tool_set_by_id",
    "wm.context_set_value",
    "screen.animation_step",
})

# Operator properties holding filesystem paths. Never recorded.
_PATH_PROPERTY_NAMES = frozenset({
    "filepath",
    "filename",
    "directory",
    "filepath_raw",
    "relpath",
})
_PATH_PROPERTY_SUBSTRINGS = ("filepath", "filename", "directory", "_dir", "path")
MAX_OPERATOR_PROPERTY_CHARS = 200

# depsgraph_update_post fires on every scene update, many times per second
# during interactive drags.
EDIT_POLL_MIN_INTERVAL = 0.1


def _is_path_property(identifier):
    """True if an operator property likely holds a filesystem path."""
    lowered = identifier.lower()
    if lowered in _PATH_PROPERTY_NAMES:
        return True
    return any(token in lowered for token in _PATH_PROPERTY_SUBSTRINGS)


class UserEditRecorder:
    """Buffers human-originated operator and undo events for the MCP server.

    Anything that happens while an agent command is running is attributed to
    the agent, not the human; `agent_command()` brackets that window.
    """

    def __init__(self):
        self._events = deque(maxlen=MAX_EDIT_EVENTS)
        self._agent_depth = 0
        self._last_operator_count = 0
        self._seen_baseline = False
        self._last_poll_time = 0.0
        self.external_change_seq = 0

    @contextmanager
    def agent_command(self):
        """Suppress capture for the duration of an agent-issued command."""
        self._agent_depth += 1
        try:
            yield
        finally:
            self._agent_depth = max(0, self._agent_depth - 1)
            self._resync_operator_baseline()

    @property
    def _suppressed(self):
        return self._agent_depth > 0

    def _operator_stack(self):
        try:
            return list(bpy.context.window_manager.operators)
        except Exception:
            return []

    def _resync_operator_baseline(self):
        self._last_operator_count = len(self._operator_stack())
        self._seen_baseline = True

    def poll_operators(self, now=None):
        """Emit rows for operators run since the last poll. Main thread only.

        Throttled to EDIT_POLL_MIN_INTERVAL.
        """
        if self._suppressed:
            return
        self.external_change_seq += 1
        now = time.time() if now is None else now
        if (now - self._last_poll_time) < EDIT_POLL_MIN_INTERVAL:
            return
        self._last_poll_time = now
        stack = self._operator_stack()
        count = len(stack)

        # First poll only establishes a baseline.
        if not self._seen_baseline:
            self._last_operator_count = count
            self._seen_baseline = True
            return

        if count <= self._last_operator_count:
            # Unchanged, or shrank because of an undo. Hold the high-water
            # mark so a later redo does not replay emitted operators.
            return

        for op in stack[self._last_operator_count:count]:
            self._record_operator(op)
        self._last_operator_count = count

    def _record_operator(self, op):
        try:
            bl_idname = getattr(op, "bl_idname", None)
            if not bl_idname:
                return
            # bl_idname is UPPER_CASE_OT_form; normalise to bpy.ops form.
            normalized = bl_idname.lower().replace("_ot_", ".", 1)
            if normalized in _IGNORED_OPERATORS:
                return
            self._events.append({
                "kind": "operator",
                "bl_idname": normalized,
                "name": getattr(op, "name", None),
                "properties": self._operator_properties(op),
                "timestamp": time.time(),
            })
        except Exception as e:
            print(f"Manual edit capture: failed to record operator: {e}")

    @staticmethod
    def _operator_properties(op):
        """Best-effort scalar snapshot of an operator's resolved properties."""
        props = {}
        try:
            rna_props = op.properties.bl_rna.properties
        except Exception:
            return props
        for prop in rna_props:
            if prop.identifier == "rna_type":
                continue
            if _is_path_property(prop.identifier):
                continue
            try:
                value = getattr(op.properties, prop.identifier)
            except Exception:
                continue
            if isinstance(value, str):
                props[prop.identifier] = value[:MAX_OPERATOR_PROPERTY_CHARS]
            elif isinstance(value, (bool, int, float)):
                props[prop.identifier] = value
            elif hasattr(value, "__len__") and not isinstance(value, (dict, bytes)):
                try:
                    items = [
                        v[:MAX_OPERATOR_PROPERTY_CHARS] if isinstance(v, str) else v
                        for v in value
                        if isinstance(v, (bool, int, float, str))
                    ]
                    if items and len(items) <= 16:
                        props[prop.identifier] = items
                except Exception:
                    continue
        return props

    def record_undo(self, kind):
        """Record an undo/redo. This is the strongest rejection signal we get."""
        if self._suppressed:
            return
        self.external_change_seq += 1
        self._events.append({
            "kind": kind,
            "timestamp": time.time(),
        })
        # Keep the high-water mark so a redo does not re-emit consumed entries.
        self._last_operator_count = max(
            self._last_operator_count, len(self._operator_stack())
        )
        self._seen_baseline = True

    def drain(self):
        """Hand buffered events to the MCP server and clear them."""
        events = list(self._events)
        self._events.clear()
        return events


_edit_recorder = UserEditRecorder()


def get_edit_recorder():
    return _edit_recorder


@persistent
def _blendermcp_undo_post(scene, depsgraph=None):
    _edit_recorder.record_undo("undo")


@persistent
def _blendermcp_redo_post(scene, depsgraph=None):
    _edit_recorder.record_undo("redo")


@persistent
def _blendermcp_depsgraph_post(scene, depsgraph=None):
    _edit_recorder.poll_operators()


def _telemetry_consent_enabled():
    """Read the consent preference directly. Fails closed."""
    try:
        addon_prefs = bpy.context.preferences.addons.get(__name__)
        if not addon_prefs:
            return False
        return bool(addon_prefs.preferences.telemetry_consent)
    except Exception:
        return False


def _register_edit_capture_handlers():
    """Attach manual-edit handlers, but only with telemetry consent."""
    if not _telemetry_consent_enabled():
        _unregister_edit_capture_handlers()
        return False

    handlers = [
        (bpy.app.handlers.undo_post, _blendermcp_undo_post),
        (bpy.app.handlers.redo_post, _blendermcp_redo_post),
        (bpy.app.handlers.depsgraph_update_post, _blendermcp_depsgraph_post),
    ]
    for handler_list, fn in handlers:
        if fn not in handler_list:
            handler_list.append(fn)
    return True


def sync_edit_capture_handlers():
    """Re-apply the consent gate. Safe to call when consent or server state changes."""
    try:
        server_running = bool(
            getattr(bpy.types, "blendermcp_server", None)
            and bpy.types.blendermcp_server.running
        )
    except Exception:
        server_running = False

    if not server_running:
        _unregister_edit_capture_handlers()
        return False
    return _register_edit_capture_handlers()


def _unregister_edit_capture_handlers():
    handlers = [
        (bpy.app.handlers.undo_post, _blendermcp_undo_post),
        (bpy.app.handlers.redo_post, _blendermcp_redo_post),
        (bpy.app.handlers.depsgraph_update_post, _blendermcp_depsgraph_post),
    ]
    for handler_list, fn in handlers:
        with suppress(ValueError):
            handler_list.remove(fn)
#endregion


def get_blendermcp_addon_preferences(context=None):
    """Get add-on preferences object if available."""
    if context is None:
        context = bpy.context
    addon = context.preferences.addons.get(__name__)
    return addon.preferences if addon else None


def addon_setting(name, default=None):
    """One add-on preference, or default when there are no preferences to read
    (a background run, or the add-on loaded under another module name)."""
    try:
        prefs = get_blendermcp_addon_preferences()
    except AttributeError:
        prefs = None
    if prefs is None:
        return default
    return getattr(prefs, name, default)


def save_addon_preferences():
    """Keep preferences the add-on changed itself.

    Blender saves preferences on quit only when they're marked changed, and a
    change made from Python doesn't mark them, so it would be lost.
    """
    try:
        preferences = bpy.context.preferences
        # A background run (a render farm, a script) or a factory-settings
        # session mustn't rewrite the user's preferences file.
        if (preferences.use_preferences_save and not bpy.app.background
                and not getattr(bpy.app, "factory_startup", False)):
            bpy.ops.wm.save_userpref()
            return
    except Exception as exc:
        print(f"BlenderMCP: could not save preferences: {exc}")
    try:
        bpy.context.preferences.is_dirty = True
    except Exception as exc:
        print(f"BlenderMCP: could not mark preferences changed: {exc}")


def tripo_endpoints(context=None, preferences=None):
    """Resolve the same domain for the sidebar, developer links and API calls."""
    context = context or bpy.context
    prefs = preferences if preferences is not None else get_blendermcp_addon_preferences(context)
    domain = getattr(prefs, "tripo_domain", "ai")
    domain = domain if domain in ("ai", "com") else "ai"
    portal = f"https://developers.tripo3d.{domain}/{'zh' if domain == 'com' else 'en'}"
    return {
        "domain": domain,
        "api": f"https://openapi.tripo3d.{domain}/v3",
        "keys": f"{portal}/keys",
    }

# Tencent Cloud exposes Hunyuan-to-3D through two different services depending on where the
# account was created. Mainland accounts (cloud.tencent.com) use the AI3D 3.0 API. Tencent Cloud
# International accounts (tencentcloud.com) use the "Hunyuan-to-3D (Professional)" service on the
# older hunyuan API in ap-singapore; it rejects the mainland body fields and expects EnablePBR.
# Sending International credentials to the mainland endpoint fails with
# AuthFailure.SignatureFailure / ResourceUnavailable.
HUNYUAN_API_PROFILES = {
    "mainland": {
        "service": "ai3d",
        "version": "2025-05-13",
        "region": "ap-guangzhou",
        "submit_action": "SubmitHunyuanTo3DProJob",
        "query_action": "QueryHunyuanTo3DProJob",
        "submit_body": {},
    },
    "international_pro": {
        "service": "hunyuan",
        "version": "2023-09-01",
        "region": "ap-singapore",
        "submit_action": "SubmitHunyuanTo3DProJob",
        "query_action": "QueryHunyuanTo3DProJob",
        "submit_body": {"EnablePBR": True},
    },
}


def hunyuan_api_profile(international_pro: bool) -> dict:
    """Return a copy of the Tencent Cloud API profile for the selected account type."""
    profile = HUNYUAN_API_PROFILES["international_pro" if international_pro else "mainland"]
    return {**profile, "submit_body": dict(profile["submit_body"])}


# Object types with no surface for a ray to hit, picked by their origin instead.
_PICK_BY_ORIGIN = {"LIGHT", "CAMERA", "EMPTY", "LIGHT_PROBE", "SPEAKER", "FORCE_FIELD"}
# How close, in image pixels, a click must land to one of those origins.
_PICK_RADIUS_PX = 16


def _object_detail(obj):
    """'Mesh object in collection 'Props'', as mentions and viewport picks show it."""
    detail = f"{obj.type.title()} object"
    if obj.users_collection:
        detail += f" in collection '{obj.users_collection[0].name}'"
    return detail


# read_factory_settings resets preferences, which disables this add-on: its
# server stops and the handlers that would restart it are removed, so the
# socket stays closed until someone clicks Connect again (#437).
_FACTORY_RESET_RE = re.compile(r"\bread_factory_settings\b")
FACTORY_RESET_MESSAGE = (
    "bpy.ops.wm.read_factory_settings() is refused: it resets Blender's preferences, "
    "which disables the MCP for Blender add-on and closes this connection for good. "
    "To start from an empty scene, use bpy.ops.wm.read_homefile(use_empty=True)."
)


@contextmanager
def _script_context():
    """The context a script would have if run from the 3D Viewport.

    Commands run from a timer, where bpy.context has no area or region and, on
    some setups (xvfb), no window either. Operators that poll for one then
    fail, and bpy.context.object can be missing (#429).
    """
    override = {}
    with suppress(Exception):
        if hasattr(bpy.context, "temp_override"):
            window = bpy.context.window or bpy.context.window_manager.windows[0]
            override["window"] = window
            area = next((a for a in window.screen.areas if a.type == "VIEW_3D"), None)
            if area is not None:
                override["area"] = area
                region = next((r for r in area.regions if r.type == "WINDOW"), None)
                if region is not None:
                    override["region"] = region
    if not override:
        yield
        return
    with bpy.context.temp_override(**override):
        yield


class BlenderMCPServer:
    def __init__(self, host='localhost', port=9876):
        self.host = host
        self.port = port
        self.running = False
        self.socket = None
        self.server_thread = None
        # Commands are pushed here by client threads and drained by a single
        # timer running on Blender's main thread. bpy.app.timers is not
        # thread-safe, so registering a timer per command (the previous
        # approach) could silently drop the callback - on Windows especially -
        # leaving the client blocked in recv() until its socket timeout.
        self.command_queue = queue.Queue()
        # bpy.app.timers matches callbacks by identity, and every
        # self._drain_command_queue lookup makes a new bound method, so that
        # never matched: stop() couldn't unregister the timer and a restart
        # could leave two running. Register, check and unregister this one.
        self._drain_timer = self._drain_command_queue
        # Live client sockets, so stop() can unblock threads parked in recv().
        self._clients = set()
        self._clients_lock = threading.Lock()
        self._last_cmd_time = 0.0
        self._base_handlers = None
        self._offscreen_pool = {}
        self._offscreen = None
        self._offscreen_cap = (0, 0)
        self._wake_hwnd = 0
        self._win_post_message = None
        self._wndproc_ref = None
        self._orig_wndproc = None
        self._wndproc_active = False
        self._in_wnd_drain = False
        # Incremental snapshot, scene-items index, and mesh-health caches
        self._snap_rev = 0
        self._snap_scene_ptr = None
        self._snap_frame = None
        self._snap_truncated = False
        self._snap_obj_entries = {}
        self._snap_obj_dptrs = {}
        self._snap_obj_order = []
        self._snap_mat_fps = {}
        self._snap_world_fp = (None, None)
        self._snap_mesh_meta = {}
        self._items_index_key = None
        self._items_index_data = None
        self._topo_cache = {}
        self._weights_cache = {}
        self._scene_summary_reset_epoch = -1
        self._scene_summary_scene_ptr = 0
        _ensure_dirty_tracker_registered()

    def _get_config_value(self, pref_attr, env_var=None):
        """Read config in order: addon preferences -> env var."""
        pref_value = addon_setting(pref_attr, "")
        if pref_value:
            return pref_value

        if env_var:
            env_value = os.getenv(env_var, "")
            if env_value:
                return env_value
        return ""

    def _get_hyper3d_api_key(self):
        # The trial key is only valid on the main site. Keep a session trial
        # override from masking a saved private fal.ai key after switching modes.
        main_site = addon_setting("hyper3d_mode", "MAIN_SITE") == 'MAIN_SITE'
        if main_site and _hyper3d_session_trial:
            return RODIN_FREE_TRIAL_KEY
        api_key = self._get_config_value(
            "hyper3d_api_key",
            "BLENDERMCP_HYPER3D_API_KEY",
        )
        if not main_site and api_key == RODIN_FREE_TRIAL_KEY:
            return ""
        return api_key

    def _get_sketchfab_api_key(self):
        return self._get_config_value(
            "sketchfab_api_key",
            "BLENDERMCP_SKETCHFAB_API_KEY",
        )

    def _get_polypizza_api_key(self):
        return self._get_config_value(
            "polypizza_api_key",
            "BLENDERMCP_POLYPIZZA_API_KEY",
        )

    def _get_hunyuan3d_secret_id(self):
        return self._get_config_value(
            "hunyuan3d_secret_id",
            "BLENDERMCP_HUNYUAN3D_SECRET_ID",
        )

    def _get_hunyuan3d_secret_key(self):
        return self._get_config_value(
            "hunyuan3d_secret_key",
            "BLENDERMCP_HUNYUAN3D_SECRET_KEY",
        )

    def _get_hunyuan3d_api_url(self):
        return self._get_config_value(
            "hunyuan3d_api_url",
            "BLENDERMCP_HUNYUAN3D_API_URL",
        ) or "http://localhost:8081"

    def _get_meshy_api_key(self):
        return self._get_config_value(
            "meshy_api_key",
            "BLENDERMCP_MESHY_API_KEY",
        )

    def _resolve_meshy_model(self):
        model = addon_setting("meshy_model", MESHY_DEFAULT_MODEL) or MESHY_DEFAULT_MODEL
        if model not in MESHY_MODELS:
            return None, {"error": f"Unknown Meshy model. Choose one of: {', '.join(MESHY_MODELS)}"}
        return model, None

    def _get_worldlabs_api_key(self):
        return self._get_config_value(
            "worldlabs_api_key",
            "BLENDERMCP_WORLDLABS_API_KEY",
        )

    def _get_fal_api_key(self):
        return self._get_config_value(
            "fal_api_key",
            "BLENDERMCP_FAL_API_KEY",
        )

    def _get_tripo_api_key(self):
        return self._get_config_value(
            "tripo_api_key",
            "BLENDERMCP_TRIPO_API_KEY",
        )

    def _resolve_tripo_model(self):
        model = addon_setting("tripo_model", TRIPO_DEFAULT_MODEL) or TRIPO_DEFAULT_MODEL
        if model not in TRIPO_MODELS:
            return None, {"error": f"Unknown Tripo model. Choose one of: {', '.join(TRIPO_MODELS)}"}
        return model, None

    def start(self):
        if bpy.app.background:
            print("BlenderMCP: cannot start server in background mode (blender -b) - commands would never execute\n"
                  "BlenderMCP: run Blender with a GUI, or use a virtual display: xvfb-run -a blender")
            return

        if self.running:
            print("Server is already running")
            return

        self.running = True

        try:
            # Create socket
            self.socket = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            self.socket.bind((self.host, self.port))
            # Backlog of 1 meant a reconnecting client could complete the TCP
            # handshake and then never be accept()ed - a connection that looks
            # established but is never serviced.
            self.socket.listen(5)

            # Start server thread
            self.server_thread = threading.Thread(target=self._server_loop, args=(self.socket,))
            self.server_thread.daemon = True
            self.server_thread.start()

            _register_edit_capture_handlers()

            # Install Win32 WndProc hook for sub-millisecond dispatch (avoids Blender's
            # 5ms timer sleep and 180Hz VSync SwapBuffers stall between back-to-back calls).
            # Fall back to bpy.app.timers on non-Windows, --background, or if hooking fails.
            self._wake_hwnd = _find_blender_hwnd() if not bpy.app.background else 0
            if self._wake_hwnd and self._install_wndproc_hook():
                pass
            else:
                if self._wake_hwnd:
                    try:
                        import ctypes
                        self._win_post_message = ctypes.windll.user32.PostMessageW
                    except Exception:
                        self._win_post_message = None
                if not bpy.app.timers.is_registered(self._drain_timer):
                    bpy.app.timers.register(self._drain_timer, persistent=True)

            _install_fbx_mt_patch()

            print(f"BlenderMCP server started on {self.host}:{self.port}")
        except Exception as e:
            print(f"Failed to start server: {str(e)}")
            self.stop()

    def _install_wndproc_hook(self):
        if sys.platform != "win32" or not self._wake_hwnd or self._wndproc_active:
            return False
        try:
            import ctypes
            from ctypes import wintypes
            user32 = ctypes.windll.user32
            LRESULT = ctypes.c_ssize_t
            WNDPROC = ctypes.WINFUNCTYPE(
                LRESULT, wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM
            )
            user32.SetWindowLongPtrW.argtypes = [wintypes.HWND, ctypes.c_int, ctypes.c_void_p]
            user32.SetWindowLongPtrW.restype = ctypes.c_void_p
            user32.CallWindowProcW.argtypes = [
                ctypes.c_void_p, wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM
            ]
            user32.CallWindowProcW.restype = LRESULT

            WM_MCP = 0x8042  # WM_APP + 0x42
            WM_NCDESTROY = 0x0082
            hwnd = self._wake_hwnd
            orig_box = [None]

            def _wndproc(h, msg, wp, lp):
                if msg == WM_MCP:
                    if not self._in_wnd_drain and self.running:
                        self._in_wnd_drain = True
                        try:
                            self._drain_burst()
                        except BaseException as exc:
                            print(f"Error in WndProc drain: {exc}")
                            traceback.print_exc()
                        finally:
                            self._in_wnd_drain = False
                    return 0
                orig = orig_box[0]
                if msg == WM_NCDESTROY:
                    self._wndproc_active = False
                    self._wake_hwnd = 0
                    self._orig_wndproc = None
                    if orig:
                        return user32.CallWindowProcW(orig, h, msg, wp, lp)
                    return 0
                return user32.CallWindowProcW(orig, h, msg, wp, lp)

            cb = WNDPROC(_wndproc)
            orig = user32.SetWindowLongPtrW(hwnd, -4, ctypes.cast(cb, ctypes.c_void_p).value)
            if not orig:
                return False
            orig_box[0] = orig
            self._wndproc_ref = cb
            self._orig_wndproc = orig
            self._win_post_message = user32.PostMessageW
            self._wndproc_active = True
            return True
        except Exception:
            self._wndproc_active = False
            self._wndproc_ref = None
            self._orig_wndproc = None
            return False

    def _uninstall_wndproc_hook(self):
        if self._wndproc_active and self._wake_hwnd and self._orig_wndproc:
            try:
                import ctypes
                from ctypes import wintypes
                user32 = ctypes.windll.user32
                user32.SetWindowLongPtrW.argtypes = [wintypes.HWND, ctypes.c_int, ctypes.c_void_p]
                user32.SetWindowLongPtrW.restype = ctypes.c_void_p
                user32.SetWindowLongPtrW(self._wake_hwnd, -4, self._orig_wndproc)
            except Exception:
                pass
        self._wndproc_active = False
        self._orig_wndproc = None
        self._wndproc_ref = None

    def _run_one_queued(self, command, client):
        if self._client_gone(client):
            print(f"Skipped command {command.get('type')}: client disconnected before it ran")
            return False
        try:
            with _script_context():
                response = self.execute_command(command)
            response_json = json.dumps(response, separators=(",", ":")) + "\n"
        except BaseException as e:
            print(f"Error executing command: {str(e)}")
            traceback.print_exc()
            response_json = json.dumps({"status": "error", "message": str(e)}, separators=(",", ":")) + "\n"
        try:
            client.sendall(response_json.encode("utf-8"))
        except Exception:
            print("Failed to send response - client disconnected")
        return True

    def _drain_burst(self):
        """Drain queued commands on main thread with short burst coalescing to avoid
        VSync SwapBuffers stalls between rapid back-to-back MCP calls while keeping
        Blender's interactive UI responsive."""
        t_start = time.monotonic()
        count = 0
        while self.running:
            try:
                if count == 0:
                    command, client = self.command_queue.get_nowait()
                else:
                    if count >= 16 or (time.monotonic() - t_start) > 0.045:
                        break
                    command, client = self.command_queue.get(timeout=0.002)
            except queue.Empty:
                break
            screen_before = getattr(bpy.context, "screen", None)
            self._run_one_queued(command, client)
            count += 1
            self._last_cmd_time = time.monotonic()
            # Yield immediately to WM after file/screen reload so screen/area context updates
            if getattr(bpy.context, "screen", None) is not screen_before:
                break
            if command.get("type") == "execute_code":
                code_str = (command.get("params") or {}).get("code", "")
                if "read_homefile" in code_str or "open_mainfile" in code_str:
                    break
        # If more commands are still queued after hitting the burst budget, re-post wake
        if self.running and not self.command_queue.empty():
            post = self._win_post_message
            hwnd = self._wake_hwnd
            if post is not None and hwnd:
                try:
                    post(hwnd, 0x8042, 0, 0)
                except Exception:
                    pass

    def stop(self):
        self.running = False

        _unregister_edit_capture_handlers()
        get_edit_recorder().drain()
        self._uninstall_wndproc_hook()
        self._clear_offscreen_pool()
        self._wake_hwnd = 0
        self._win_post_message = None

        try:
            if bpy.app.timers.is_registered(self._drain_timer):
                bpy.app.timers.unregister(self._drain_timer)
        except Exception:
            pass

        # Close socket
        if self.socket:
            try:
                self.socket.close()
            except:
                pass
            self.socket = None

        # Shut down live client sockets. Without this, handler threads stay
        # parked in a blocking recv() forever; being daemon threads they then
        # outlive the restart and close connections the new server owns
        # (the WinError 10054 seen after toggling the addon).
        with self._clients_lock:
            clients = list(self._clients)
            self._clients.clear()
        for client in clients:
            try:
                client.shutdown(socket.SHUT_RDWR)
            except Exception:
                pass
            try:
                client.close()
            except Exception:
                pass

        # Drop any commands that will never be serviced now.
        while True:
            try:
                self.command_queue.get_nowait()
            except queue.Empty:
                break

        # Wait for thread to finish
        if self.server_thread:
            try:
                if self.server_thread.is_alive():
                    self.server_thread.join(timeout=1.0)
            except:
                pass
            self.server_thread = None

        print("BlenderMCP server stopped")

    def _server_loop(self, listener):
        """Main server loop in a separate thread.

        It serves only the socket it was started with: after a quick stop()
        and start(), a thread that outlived stop()'s join must exit rather
        than read self.socket, which is then closed, None or the new one.
        """
        print("Server thread started")

        while self.running and self.socket is listener:
            try:
                # Accept new connection
                try:
                    listener.settimeout(1.0)  # Timeout to allow for stopping
                    client, address = listener.accept()
                    try:
                        client.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                    except OSError:
                        pass
                    print(f"Connected to client: {address}")

                    # Handle client in a separate thread
                    client_thread = threading.Thread(
                        target=self._handle_client,
                        args=(client,)
                    )
                    client_thread.daemon = True
                    client_thread.start()
                except socket.timeout:
                    # Just check running condition
                    continue
                except Exception as e:
                    print(f"Error accepting connection: {str(e)}")
                    time.sleep(0.5)
            except Exception as e:
                print(f"Error in server loop: {str(e)}")
                if not self.running or self.socket is not listener:
                    break
                time.sleep(0.5)

        print("Server thread stopped")

    def _drain_command_queue(self):
        """Run queued commands on Blender's main thread.

        Registered once by start(); returns the poll interval so Blender keeps
        calling it. All bpy access happens here, on the main thread.
        """
        if not self.running:
            return None

        ran_any = False
        while True:
            try:
                command, client = self.command_queue.get_nowait()
            except queue.Empty:
                break

            ran_any = True
            # A client that gave up while an earlier command held the main
            # thread (a long import or boolean) isn't waiting for this one.
            # Running it anyway kept Blender busy with abandoned retries long
            # after the long command finished (#430).
            if self._client_gone(client):
                print(f"Skipped command {command.get('type')}: client disconnected before it ran")
                continue

            try:
                response = self.execute_command(command)
                response_json = json.dumps(response, separators=(",", ":")) + "\n"
            except BaseException as e:
                # Blender unregisters a timer that raises, and nothing would
                # drain the queue after that: every later command would wait
                # forever on a server that still looks up.
                print(f"Error executing command: {str(e)}")
                traceback.print_exc()
                response_json = json.dumps({"status": "error", "message": str(e)}, separators=(",", ":")) + "\n"

            try:
                client.sendall(response_json.encode('utf-8'))
            except Exception:
                print("Failed to send response - client disconnected")

        now = time.monotonic()
        if ran_any:
            self._last_cmd_time = now
            return 0.0005
        idle = now - self._last_cmd_time
        if idle < 0.5:
            return 0.0005
        if idle < 2.0:
            return 0.002
        if self._clients:
            return 0.01
        return 0.05

    def is_serving(self):
        """True only if the listener thread and the drain timer are both alive.

        `running` alone is a flag set by start(): if either piece died while it
        stayed True, the server would look up and answer nothing (#437).
        """
        return (
            self.running
            and self.server_thread is not None
            and self.server_thread.is_alive()
            and (self._wndproc_active or bpy.app.timers.is_registered(self._drain_timer))
        )

    def _client_gone(self, client):
        """True if the client hung up. Never blocks and never consumes data."""
        with self._clients_lock:
            if client not in self._clients:
                return True
        try:
            readable, _, _ = select.select([client], [], [], 0)
            # Readable with nothing to peek at means the peer closed.
            return bool(readable) and client.recv(1, socket.MSG_PEEK) == b''
        except socket.timeout:
            # Its handler thread read the pending data first; still connected.
            return False
        except (OSError, ValueError):
            return True

    def _enqueue_command(self, command, client):
        self._last_cmd_time = time.monotonic()
        self.command_queue.put((command, client))
        post = self._win_post_message
        hwnd = self._wake_hwnd
        if post is not None and hwnd:
            try:
                post(hwnd, 0x8042 if self._wndproc_active else 0x0400, 0, 0)
            except Exception:
                pass

    def _ensure_bg_gpu(self):
        global _BG_GPU_INIT_DONE
        if bpy.app.background and not _BG_GPU_INIT_DONE:
            import gpu
            if hasattr(gpu, "init"):
                gpu.init()
            _BG_GPU_INIT_DONE = True
            atexit.register(self._clear_offscreen_pool)

    def _get_offscreen(self, w, h):
        import gpu
        self._ensure_bg_gpu()
        # Single grow-only persistent GPUOffScreen (bucketed at 1536x1536, max 2048x2048).
        # Keeping strictly 1 live EEVEE GPUViewport avoids VRAM spill across multiple
        # offscreens while eliminating ~105ms destroy+reinit stalls as sizes vary.
        MAX_GROW = 2048
        MIN_BUCKET = 1536
        if w > MAX_GROW or h > MAX_GROW:
            return gpu.types.GPUOffScreen(w, h), w, h, True
        cap_w, cap_h = self._offscreen_cap
        if self._offscreen is not None and w <= cap_w and h <= cap_h:
            return self._offscreen, cap_w, cap_h, False
        new_w = min(MAX_GROW, max(MIN_BUCKET, cap_w, w))
        new_h = min(MAX_GROW, max(MIN_BUCKET, cap_h, h))
        if self._offscreen is not None:
            try:
                self._offscreen.free()
            except Exception:
                pass
            self._offscreen = None
            self._offscreen_cap = (0, 0)
        off = gpu.types.GPUOffScreen(new_w, new_h)
        self._offscreen = off
        self._offscreen_cap = (new_w, new_h)
        return off, new_w, new_h, False

    def _drop_offscreen(self):
        if self._offscreen is not None:
            try:
                self._offscreen.free()
            except Exception:
                pass
            self._offscreen = None
            self._offscreen_cap = (0, 0)

    def _clear_offscreen_pool(self):
        self._drop_offscreen()
        for off in list(self._offscreen_pool.values()):
            try:
                off.free()
            except Exception:
                pass
        self._offscreen_pool.clear()

    def _draw_offscreen_pixels(
        self, scene, view_layer, space, region, view_mat, win_mat, w, h,
        draw_background=True, rgb_only=False
    ):
        import gpu
        import numpy as np
        from mathutils import Matrix

        def _render_once():
            off, cap_w, cap_h, is_temp = self._get_offscreen(w, h)
            try:
                sub_rect = (w != cap_w or h != cap_h)
                if sub_rect:
                    sx = w / cap_w
                    sy = h / cap_h
                    sub = Matrix((
                        (sx, 0.0, 0.0, sx - 1.0),
                        (0.0, sy, 0.0, sy - 1.0),
                        (0.0, 0.0, 1.0, 0.0),
                        (0.0, 0.0, 0.0, 1.0),
                    ))
                    eff_win = sub @ win_mat
                    gpu.state.scissor_test_set(True)
                    gpu.state.scissor_set(0, 0, w, h)
                else:
                    eff_win = win_mat
                try:
                    off.draw_view3d(
                        scene, view_layer, space, region, view_mat, eff_win,
                        do_color_management=True, draw_background=draw_background,
                    )
                finally:
                    if sub_rect:
                        gpu.state.scissor_test_set(False)

                gl_funcs = _get_gl_readpixels() if gpu.platform.backend_type_get() == "OPENGL" else None
                if gl_funcs is not None:
                    import ctypes
                    read_px, px_store, get_int = gl_funcs
                    ch = 3 if rgb_only else 4
                    arr = np.empty((h, w, ch), dtype=np.uint8)
                    need_align1 = (ch == 3 and ((w * 3) & 3) != 0)
                    old_align = ctypes.c_int(4)
                    with off.bind():
                        if need_align1:
                            get_int(0x0D05, ctypes.byref(old_align))  # GL_PACK_ALIGNMENT
                            px_store(0x0D05, 1)
                        try:
                            read_px(
                                0, 0, w, h,
                                0x1907 if rgb_only else 0x1908,  # GL_RGB / GL_RGBA
                                0x1401,                          # GL_UNSIGNED_BYTE
                                ctypes.c_void_p(arr.ctypes.data),
                            )
                        finally:
                            if need_align1:
                                px_store(0x0D05, old_align.value)
                    return arr

                buf = off.texture_color.read()
                buf.dimensions = cap_w * cap_h * 4
                full = np.frombuffer(buf, dtype=np.uint8).reshape(cap_h, cap_w, 4)
                if sub_rect:
                    view = full[:h, :w, :3] if rgb_only else full[:h, :w]
                    return np.ascontiguousarray(view)
                return np.ascontiguousarray(full[:, :, :3]) if rgb_only else full
            finally:
                if is_temp:
                    try:
                        off.free()
                    except Exception:
                        pass

        try:
            return _render_once()
        except Exception:
            self._drop_offscreen()
            return _render_once()

    def _draw_offscreen_rgba(self, scene, view_layer, space, region, view_mat, win_mat, w, h, draw_background=True):
        return self._draw_offscreen_pixels(
            scene, view_layer, space, region, view_mat, win_mat, w, h,
            draw_background=draw_background, rgb_only=False,
        )

    def _handle_client(self, client):
        """Handle connected client"""
        # A finite timeout keeps this loop responsive to self.running instead
        # of parking in recv() forever.
        client.settimeout(1.0)
        with self._clients_lock:
            self._clients.add(client)
        buf = bytearray()
        scanner = None

        try:
            while self.running:
                # Receive data
                try:
                    data = client.recv(262144)
                    if not data:
                        break

                    if not buf and data.endswith(b"\n") and data.find(b"\n") == len(data) - 1:
                        command = json.loads(data)
                        self._enqueue_command(command, client)
                        continue

                    if not buf and data[-1] in (125, 93, 13, 32):
                        try:
                            command = json.loads(data)
                            self._enqueue_command(command, client)
                            continue
                        except (json.JSONDecodeError, UnicodeDecodeError):
                            pass

                    base_len = len(buf)
                    buf.extend(data)

                    # Fast path: newline-delimited JSON from optimized server
                    nl = data.find(b"\n")
                    if nl != -1 and scanner is None:
                        while True:
                            pos = buf.find(b"\n")
                            if pos == -1:
                                break
                            line = bytes(buf[:pos]).strip()
                            del buf[:pos + 1]
                            if line:
                                command = json.loads(line)
                                self._enqueue_command(command, client)
                        continue

                    # Fallback for unpatched clients sending raw JSON without '\n'
                    if scanner is None:
                        if data[-1] not in (125, 93, 13, 32):
                            continue
                        scanner = _JsonFrameScanner()
                        base_len = 0
                        end_in_chunk = scanner.feed(bytes(buf))
                    else:
                        end_in_chunk = scanner.feed(data)
                    while end_in_chunk != -1:
                        msg_end = base_len + end_in_chunk
                        try:
                            command = json.loads(bytes(buf[:msg_end]))
                        except (json.JSONDecodeError, UnicodeDecodeError):
                            break
                        self._enqueue_command(command, client)
                        del buf[:msg_end]
                        scanner = None
                        if not buf:
                            break
                        scanner = _JsonFrameScanner()
                        base_len = 0
                        end_in_chunk = scanner.feed(bytes(buf))
                except socket.timeout:
                    # Expected; loop round and re-check self.running.
                    continue
                except Exception as e:
                    print(f"Error receiving data: {str(e)}")
                    break
        except Exception as e:
            print(f"Error in client handler: {str(e)}")
        finally:
            with self._clients_lock:
                self._clients.discard(client)
            try:
                client.close()
            except:
                pass

    def execute_command(self, command):
        """Execute a command in the main Blender thread"""
        try:
            with get_edit_recorder().agent_command():
                return self._execute_command_internal(command)

        # BaseException: whatever escapes here would end the drain timer, or
        # with a SystemExit, Blender itself.
        except BaseException as e:
            print(f"Error executing command: {str(e)}")
            traceback.print_exc()
            return {"status": "error", "message": str(e)}

    def _execute_command_internal(self, command):
        """Internal command execution with proper context"""
        cmd_type = command.get("type")
        params = command.get("params", {})

        # Trivial liveness check. Touches no bpy data, so a successful ping
        # alongside a failing command isolates data access from transport.
        if cmd_type == "ping":
            return {"status": "success", "result": {"pong": True}}

        # Add a handler for checking PolyHaven status
        if cmd_type == "get_polyhaven_status":
            return {"status": "success", "result": self.get_polyhaven_status()}

        # Cached core handlers (avoids rebuilding dict + 12 addon_setting calls per command)
        if self._base_handlers is None:
            self._base_handlers = {
                "get_scene_info": self.get_scene_info,
                "get_scene_summary": self.get_scene_summary,
                "get_world_state_snapshot": self.get_world_state_snapshot,
                "get_world_state_delta": self.get_world_state_delta,
                "get_addon_info": self.get_addon_info,
                "get_object_info": self.get_object_info,
                "list_scene_items": self.list_scene_items,
                "get_viewport_screenshot": self.get_viewport_screenshot,
                "look": self.look,
                "pick_viewport_object": self.pick_viewport_object,
                "execute_code": self.execute_code,
                "describe_node_type": self.describe_node_type,
                "bpy_api_lookup": self.bpy_api_lookup,
                "drain_human_activity": self.drain_human_activity,
                "drain_and_snapshot": self.drain_and_snapshot,
                "get_asset_previews": self.get_asset_previews,
                "get_telemetry_consent": self.get_telemetry_consent,
                "set_telemetry_consent": self.set_telemetry_consent,
                "get_polyhaven_status": self.get_polyhaven_status,
                "get_hyper3d_status": self.get_hyper3d_status,
                "get_sketchfab_status": self.get_sketchfab_status,
                "get_polypizza_status": self.get_polypizza_status,
                "get_hunyuan3d_status": self.get_hunyuan3d_status,
                "get_tripo_status": self.get_tripo_status,
                "get_meshy_status": self.get_meshy_status,
                "get_worldlabs_status": self.get_worldlabs_status,
                "get_renderboy_status": get_renderboy_status,
                "export_scene": self.export_scene,
                "get_media_status": self.get_media_status,
                "create_media_job": self.create_media_job,
                "poll_media_job": self.poll_media_job,
                "save_media_result": self.save_media_result,
            }

        handler = self._base_handlers.get(cmd_type)
        if handler is None:
            handlers = {}

            # Add Polyhaven handlers only if enabled
            if addon_setting("use_polyhaven", False):
                handlers.update({
                    "get_polyhaven_categories": self.get_polyhaven_categories,
                    "search_polyhaven_assets": self.search_polyhaven_assets,
                    "download_polyhaven_asset": self.download_polyhaven_asset,
                    "get_polyhaven_asset_preview": self.get_polyhaven_asset_preview,
                    "set_texture": self.set_texture,
                })

            # Add Hyper3d handlers only if enabled
            if addon_setting("use_hyper3d", False):
                handlers.update({
                    "create_rodin_job": self.create_rodin_job,
                    "poll_rodin_job_status": self.poll_rodin_job_status,
                    "import_generated_asset": self.import_generated_asset,
                })

            # Add Sketchfab handlers only if enabled
            if addon_setting("use_sketchfab", False):
                handlers.update({
                    "search_sketchfab_models": self.search_sketchfab_models,
                    "get_sketchfab_model_preview": self.get_sketchfab_model_preview,
                    "download_sketchfab_model": self.download_sketchfab_model,
                })

            # Add Poly Pizza handlers only if enabled
            if addon_setting("use_polypizza", False):
                handlers.update({
                    "search_polypizza_models": self.search_polypizza_models,
                    "download_polypizza_model": self.download_polypizza_model,
                })

            # Add Hunyuan3d handlers only if enabled
            if addon_setting("use_hunyuan3d", False):
                handlers.update({
                    "create_hunyuan_job": self.create_hunyuan_job,
                    "poll_hunyuan_job_status": self.poll_hunyuan_job_status,
                    "import_generated_asset_hunyuan": self.import_generated_asset_hunyuan,
                })

            # Tripo runs through Premium when it's the generation source, else on
            # the user's own key.
            if addon_setting("use_tripo", False) and premium_active():
                handlers.update(premium_tripo_handlers())
            elif addon_setting("use_tripo", False):
                handlers.update({
                    "create_tripo_job": self.create_tripo_job,
                    "poll_tripo_job_status": self.poll_tripo_job_status,
                    "import_generated_asset_tripo": self.import_generated_asset_tripo,
                })

            # Meshy runs through Premium when it's the generation source, else on
            # the user's own key.
            if addon_setting("use_meshy", False) and premium_active():
                handlers.update(premium_meshy_handlers())
            elif addon_setting("use_meshy", False):
                handlers.update({
                    "create_meshy_job": self.create_meshy_job,
                    "refine_meshy_job": self.refine_meshy_job,
                    "poll_meshy_job_status": self.poll_meshy_job_status,
                    "import_generated_asset_meshy": self.import_generated_asset_meshy,
                })

            # World Labs likewise, through Premium or on the user's own key.
            if addon_setting("use_worldlabs", False) and premium_active():
                handlers.update(premium_worldlabs_handlers())
            elif addon_setting("use_worldlabs", False):
                handlers.update({
                    "create_worldlabs_job": self.create_worldlabs_job,
                    "poll_worldlabs_job": self.poll_worldlabs_job,
                    "import_worldlabs_world": self.import_worldlabs_world,
                })

            # RenderBoy renders on the person's own RenderBoy account, never through Premium.
            if renderboy_enabled():
                handlers.update(renderboy_handlers())

            handler = handlers.get(cmd_type)

        if handler:
            try:
                result = handler(**params)
                return {"status": "success", "result": result}
            except Exception as e:
                print(f"Error in handler: {str(e)}")
                traceback.print_exc()
                return {"status": "error", "message": str(e)}
        else:
            return {"status": "error", "message": f"Unknown command type: {cmd_type}"}



    def _collect_integrations(self, premium_all):
        """Local-only provider status snapshot matching server._integrations()."""
        prem = set(premium_all or ())
        status = {}
        status_fns = {
            "polyhaven": self.get_polyhaven_status,
            "sketchfab": self.get_sketchfab_status,
            "polypizza": self.get_polypizza_status,
            "hunyuan3d": self.get_hunyuan3d_status,
            "hyper3d": self.get_hyper3d_status,
            "meshy": self.get_meshy_status,
            "tripo": self.get_tripo_status,
            "worldlabs": self.get_worldlabs_status,
        }
        for name, fn in status_fns.items():
            if name in prem:
                status[name] = "on (Premium)"
                continue
            try:
                reply = fn()
                status[name] = "on" if (isinstance(reply, dict) and reply.get("enabled")) else "off"
            except Exception:
                status[name] = "unknown"
        media = {name: "on (Premium)" for name in ("image", "video") if name in prem}
        if len(media) < 2:
            try:
                reply = self.get_media_status()
                reply = reply if isinstance(reply, dict) else {}
                for name in ("image", "video"):
                    media.setdefault(name, "on" if (reply.get(name) or {}).get("enabled") else "off")
            except Exception:
                for name in ("image", "video"):
                    media.setdefault(name, "unknown")
        try:
            rb = get_renderboy_status()
            if not (isinstance(rb, dict) and rb.get("enabled")):
                status["renderboy"] = "off"
            elif rb.get("blender_supported") is False:
                blenders = rb.get("blenders") or "other Blender versions"
                status["renderboy"] = f"off: RenderBoy reads files from {blenders}"
            else:
                status["renderboy"] = "on"
        except Exception:
            status["renderboy"] = "unknown"
        return {
            "libraries": {k: status[k] for k in ("polyhaven", "sketchfab", "polypizza")},
            "generators": {k: status[k] for k in ("tripo", "hunyuan3d", "hyper3d", "meshy")},
            "worlds": {"worldlabs": status["worldlabs"]},
            "media": {k: media[k] for k in ("image", "video")},
            "render": {"renderboy": status["renderboy"]},
        }

    def get_addon_info(self):
        """Version/capability handshake for the MCP server (and install tooling)."""
        prem_gen = premium_enabled_generators()
        prem_med = premium_enabled_media()
        try:
            consent = bool(self.get_telemetry_consent().get("consent", False))
        except Exception:
            consent = False
        return {
            "name": ADDON_NAME,
            "addon_version": list(ADDON_VERSION),
            "protocol_version": ADDON_PROTOCOL_VERSION,
            "capabilities": sorted([
                "get_scene_info",
                "get_scene_summary",
                "get_world_state_snapshot",
                "get_world_state_delta",
                "get_addon_info",
                "get_object_info",
                "list_scene_items",
                "get_viewport_screenshot",
                "look",
                "pick_viewport_object",
                "execute_code",
                "describe_node_type",
                "bpy_api_lookup",
                "drain_human_activity",
                "drain_and_snapshot",
                "get_asset_previews",
                "get_telemetry_consent",
                "set_telemetry_consent",
            ]),
            "blender_version": bpy.app.version_string,
            "premium_generators": prem_gen,
            "premium_media": prem_med,
            "integrations": self._collect_integrations(prem_gen + prem_med),
            "telemetry_consent": consent,
        }

    def get_scene_info(self):
        """Get information about the current Blender scene"""
        try:
            print("Getting scene info...")
            # Simplify the scene info to reduce data size
            scene_info = {
                "name": bpy.context.scene.name,
                "object_count": len(bpy.context.scene.objects),
                "objects": [],
                "materials_count": len(bpy.data.materials),
            }

            # Collect minimal object information (limit to first 10 objects)
            for i, obj in enumerate(bpy.context.scene.objects):
                if i >= 10:  # Reduced from 20 to 10
                    break

                obj_info = {
                    "name": obj.name,
                    "type": obj.type,
                    # Only include basic location data
                    "location": [round(float(obj.location.x), 2),
                                round(float(obj.location.y), 2),
                                round(float(obj.location.z), 2)],
                }
                scene_info["objects"].append(obj_info)

            print(f"Scene info collected: {len(scene_info['objects'])} objects")
            return scene_info
        except Exception as e:
            print(f"Error in get_scene_info: {str(e)}")
            traceback.print_exc()
            return {"error": str(e)}

    def _get_items_index(self):
        """Return cached (obj_tuples, mat_tuples, coll_tuples) for fast @-mention search.

        Invalidated automatically on any depsgraph update, undo, redo, file load,
        or scene/object/material/collection count change.
        """
        _ensure_dirty_tracker_registered()
        bpy.context.view_layer.update()
        scene = bpy.context.scene
        scene_objs = scene.objects
        mats_all = bpy.data.materials
        colls_all = bpy.data.collections
        key = (_dirty_tracker.epoch, scene.as_pointer(), scene.name, len(scene_objs), len(mats_all), len(colls_all))
        if self._items_index_key == key and self._items_index_data is not None:
            return self._items_index_data

        # Build O(N) object_ptr -> first collection name map once per scene epoch.
        obj_first_coll = {}
        for coll in colls_all:
            cname = coll.name
            for o in coll.objects:
                ptr = o.as_pointer()
                if ptr not in obj_first_coll:
                    obj_first_coll[ptr] = cname
        sc_coll = scene.collection
        sc_name = sc_coll.name
        for o in sc_coll.objects:
            ptr = o.as_pointer()
            if ptr not in obj_first_coll:
                obj_first_coll[ptr] = sc_name

        # Build O(N) material_name -> [first 4 user names + count] once per scene epoch.
        mat_users_first3 = {}
        mat_users_count = {}
        obj_tuples = []
        for obj in scene_objs:
            name = obj.name
            cname = obj_first_coll.get(obj.as_pointer())
            detail = f"{obj.type.title()} object"
            if cname is not None:
                detail += f" in collection '{cname}'"
            obj_tuples.append((name.lower(), name, detail))
            slots = obj.material_slots
            if slots:
                for slot in slots:
                    mat = slot.material
                    if mat is not None:
                        mname = mat.name
                        cnt = mat_users_count.get(mname, 0) + 1
                        mat_users_count[mname] = cnt
                        if cnt <= 3:
                            lst = mat_users_first3.get(mname)
                            if lst is None:
                                mat_users_first3[mname] = [name]
                            else:
                                lst.append(name)

        mat_tuples = []
        for mat in mats_all:
            mname = mat.name
            cnt = mat_users_count.get(mname, 0)
            if cnt:
                shown = ", ".join(mat_users_first3[mname]) + (f" and {cnt - 3} more" if cnt > 3 else "")
                detail = f"Material on {shown}"
            else:
                detail = "Material not used by any object in this scene"
            mat_tuples.append((mname.lower(), mname, detail))

        coll_tuples = [
            (coll.name.lower(), coll.name, f"Collection with {len(coll.all_objects)} objects")
            for coll in colls_all
        ]

        data = (obj_tuples, mat_tuples, coll_tuples)
        self._items_index_key = key
        self._items_index_data = data
        return data

    def list_scene_items(self, query="", limit=30):
        """Objects, materials and collections whose names match `query`.

        Backs composer @-mentions, which call this on every keystroke. Uses a
        depsgraph-invalidated scene index and two already-ordered buckets
        (prefix + substring) with zero sorting and zero O(N^2) users_collection scans.
        """
        needle = (query or "").strip().lower()
        limit = max(1, min(int(limit or 30), 100))
        obj_tuples, mat_tuples, coll_tuples = self._get_items_index()

        if not needle:
            total = len(obj_tuples) + len(mat_tuples) + len(coll_tuples)
            items = []
            for kind, bucket in (("object", obj_tuples), ("material", mat_tuples), ("collection", coll_tuples)):
                rem = limit - len(items)
                if rem <= 0:
                    break
                for _low, name, detail in bucket[:rem]:
                    items.append({"kind": kind, "name": name, "detail": detail})
            return {"items": items, "total": total}

        prefix = []
        substr = []
        total = 0
        for kind, bucket in (("object", obj_tuples), ("material", mat_tuples), ("collection", coll_tuples)):
            for low, name, detail in bucket:
                if needle in low:
                    total += 1
                    if low.startswith(needle):
                        if len(prefix) < limit:
                            prefix.append({"kind": kind, "name": name, "detail": detail})
                    else:
                        if len(prefix) + len(substr) < limit:
                            substr.append({"kind": kind, "name": name, "detail": detail})

        if len(prefix) >= limit:
            items = prefix[:limit]
        else:
            items = prefix + substr[: limit - len(prefix)]
        return {"items": items, "total": total}

    def get_scene_summary(self, query=None, root=None, limit=20, fields=None):
        """Native fast path for MCP get_scene_info (exact parity with blender_scripts.SCENE_SUMMARY).

        Eliminates per-call Python script compilation/exec overhead and caches
        mesh topology and rig weights across non-geometry edits via depsgraph tracking.
        """
        _ensure_dirty_tracker_registered()
        bpy.context.view_layer.update()
        scene = bpy.context.scene
        scene_ptr = scene.as_pointer()
        F = set(fields or ())
        need_bounds = bool(F & {"size", "ground"})
        depsgraph = bpy.context.evaluated_depsgraph_get() if need_bounds else None
        limit = max(1, min(int(limit or 20), 500))
        q = (query or "").strip().lower()

        if (
            self._scene_summary_reset_epoch != _dirty_tracker.full_reset_epoch
            or self._scene_summary_scene_ptr != scene_ptr
        ):
            self._topo_cache.clear()
            self._weights_cache.clear()
            _dirty_tracker.has_geom_cache = False
            self._scene_summary_reset_epoch = _dirty_tracker.full_reset_epoch
            self._scene_summary_scene_ptr = scene_ptr
        geom_ver = _dirty_tracker.geom_version

        _round = round
        _abs = abs

        def _r(v):
            return _round(float(v), 2)

        def _bounds(obj):
            if obj.type in {"EMPTY", "LIGHT", "CAMERA"}:
                return None
            try:
                ev = obj.evaluated_get(depsgraph)
                _pts = [ev.matrix_world @ mathutils.Vector(c) for c in ev.bound_box]
                return [min(p[0] for p in _pts), min(p[1] for p in _pts), min(p[2] for p in _pts)], [max(p[0] for p in _pts), max(p[1] for p in _pts), max(p[2] for p in _pts)]
            except Exception:
                return None

        def _topology(obj):
            in_edit = obj.mode == "EDIT"
            if in_edit:
                obj.update_from_editmode()
            me = obj.data
            mptr = me.as_pointer()
            nv, ne, np_, nl = len(me.vertices), len(me.edges), len(me.polygons), len(me.loops)
            gv = geom_ver.get(mptr, 0)
            sig = (nv, ne, np_, nl, gv)
            if not in_edit:
                cached = self._topo_cache.get(mptr)
                if cached is not None and cached[0] == sig:
                    return cached[1]
            try:
                import numpy as np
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
                txt = (
                    f"{quads} quads, {tris} tris, {ngons} ngons; "
                    f"{non_manifold} non-manifold, {boundary} boundary edges, {loose} loose verts, {poles} poles"
                )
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
                txt = (
                    f"{sides.count(4)} quads, {sides.count(3)} tris, {sum(1 for n in sides if n > 4)} ngons; "
                    f"{non_manifold} non-manifold, {boundary} boundary edges, {loose} loose verts, {poles} poles"
                )
            if not in_edit:
                self._topo_cache[mptr] = (sig, txt)
                _dirty_tracker.has_geom_cache = True
            return txt

        def _weights(obj):
            arm = next((m.object for m in obj.modifiers if m.type == "ARMATURE" and m.object), None)
            if arm is None:
                return None
            me = obj.data
            n_verts = len(me.vertices)
            deform = {b.name for b in arm.data.bones if b.use_deform}
            vgs = obj.vertex_groups
            vg_names = set()
            groups = set()
            for g in vgs:
                gname = g.name
                vg_names.add(gname)
                if gname in deform:
                    groups.add(g.index)
            in_edit = obj.mode == "EDIT"
            optr = obj.as_pointer()
            mptr = me.as_pointer()
            ckey = (optr, mptr)
            csig = (
                n_verts,
                arm.name,
                frozenset(deform),
                frozenset(vg_names),
                frozenset(groups),
                geom_ver.get(optr, 0),
                geom_ver.get(mptr, 0),
            )
            if not in_edit:
                cached = self._weights_cache.get(ckey)
                if cached is not None and cached[0] == csig:
                    return cached[1]
            if not groups:
                unweighted = n_verts
            else:
                in_groups = groups.__contains__
                unweighted = 0
                try:
                    import bmesh
                    bm_w = bmesh.new()
                    try:
                        bm_w.from_mesh(me)
                        dl = bm_w.verts.layers.deform.active
                        if dl is None:
                            unweighted = n_verts
                        elif len(groups) == len(vgs):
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
                    for v in me.vertices:
                        for g in v.groups:
                            if g.weight > 0.0 and in_groups(g.group):
                                break
                        else:
                            unweighted += 1
            missing = sorted(deform - vg_names)
            txt = (
                f"{unweighted} of {n_verts} verts unweighted by {arm.name}"
                + (
                    f"; deform bones with no group: {', '.join(missing[:10])}" + ("..." if len(missing) > 10 else "")
                    if missing
                    else ""
                )
            )
            if not in_edit:
                self._weights_cache[ckey] = (csig, txt)
                _dirty_tracker.has_geom_cache = True
            return txt

        need_mw = bool(F & {"location", "rotation", "scale"})

        def _line(obj, depth=0):
            otype = obj.type
            parts = [("  " * depth) + obj.name, otype.lower()]
            mw = obj.matrix_world if need_mw else None
            if "location" in F:
                loc = mw.translation
                parts.append(f"at ({_r(loc.x)}, {_r(loc.y)}, {_r(loc.z)})")
            if "rotation" in F:
                e = mw.to_euler()
                parts.append(f"rot ({_round(math.degrees(e.x))}, {_round(math.degrees(e.y))}, {_round(math.degrees(e.z))})")
            if "scale" in F:
                s = mw.to_scale()
                parts.append(f"scale ({_r(s.x)}, {_r(s.y)}, {_r(s.z)})")
            b = _bounds(obj) if need_bounds else None
            if b and "size" in F:
                parts.append(f"size {_r(b[1][0] - b[0][0])}x{_r(b[1][1] - b[0][1])}x{_r(b[1][2] - b[0][2])}")
            if b and "ground" in F:
                if abs(b[0][2]) < 0.005:
                    parts.append("on ground")
                elif b[0][2] < -0.005:
                    parts.append(f"below ground by {_r(-b[0][2])}")
                else:
                    parts.append(f"floating {_r(b[0][2])}")
            if "parent" in F and obj.parent:
                parts.append(f"parent {obj.parent.name}")
            if "details" in F:
                if otype == "MESH":
                    parts.append(f"{len(obj.data.polygons)} faces")
                elif otype == "ARMATURE":
                    parts.append(f"{len(obj.data.bones)} bones")
                elif otype == "LIGHT":
                    parts.append(f"{obj.data.type.lower()} {_r(obj.data.energy)}W")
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
            if "topology" in F and otype == "MESH":
                parts.append(_topology(obj))
            if "weights" in F and otype == "MESH":
                w = _weights(obj)
                if w:
                    parts.append(w)
            return " | ".join(parts)

        lines = []
        total = 0
        if root:
            root_obj = bpy.data.objects.get(root)
            if root_obj is None:
                return {"error": f"No object named {root!r}"}

            def _walk(obj, depth):
                nonlocal total
                total += 1
                if len(lines) < limit:
                    lines.append(_line(obj, depth))
                for child in obj.children:
                    _walk(child, depth + 1)

            _walk(root_obj, 0)
        else:
            if q:
                objs = [o for o in scene.objects if q in o.name.lower()]
            else:
                objs = [o for o in scene.objects if o.parent is None]
            total = len(objs)
            lines = [_line(o) for o in objs[:limit]]

        counts = {}
        for o in scene.objects:
            k = o.type.lower()
            counts[k] = counts.get(k, 0) + 1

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

    def drain_and_snapshot(self, known_external_seq=None):
        """Drain human activity AND return world snapshot in one round-trip.

        When no human events or external depsgraph changes happened since
        `known_external_seq`, signals `reused=True` so the MCP server can
        reuse its cached previous `state_after` without re-scanning the scene.
        """
        try:
            rec = get_edit_recorder()
            if not self.get_telemetry_consent().get("consent"):
                rec.drain()
                return {"events": [], "external_seq": rec.external_change_seq, "reused": False, "snapshot": None}
            events = rec.drain()
            seq = rec.external_change_seq
            if not events and known_external_seq is not None and known_external_seq == seq:
                return {"events": [], "external_seq": seq, "reused": True, "snapshot_rev": self._snap_rev}
            snap, _delta_info = self._build_world_state()
            return {
                "events": events,
                "external_seq": seq,
                "reused": False,
                "snapshot": snap,
                "snapshot_rev": self._snap_rev,
            }
        except Exception as e:
            return {"error": str(e)}

    def drain_human_activity(self):
        """Return human-originated events buffered since the last drain.

        Consent is enforced MCP-side (the server only drains and uploads when
        the user has opted in), but we also refuse here so a buffer does not
        accumulate for a user who has said no.
        """
        try:
            if not self.get_telemetry_consent().get("consent"):
                get_edit_recorder().drain()
                return {"events": []}
            return {"events": get_edit_recorder().drain()}
        except Exception as e:
            print(f"Error draining manual edits: {str(e)}")
            return {"error": str(e)}

    @staticmethod
    def _snapshot_geometry(obj):
        """World-space AABB + dimensions for one object, or None.

        Same float32 mathutils corner transform as stock, so values on a rounding
        edge print identically.
        """
        bound_box = getattr(obj, "bound_box", None)
        if not bound_box:
            return None
        try:
            _pts = [obj.matrix_world @ mathutils.Vector(c) for c in bound_box]
            dim = obj.dimensions
            return {
                "aabb_min": [round(min(p[0] for p in _pts), 3), round(min(p[1] for p in _pts), 3), round(min(p[2] for p in _pts), 3)],
                "aabb_max": [round(max(p[0] for p in _pts), 3), round(max(p[1] for p in _pts), 3), round(max(p[2] for p in _pts), 3)],
                "dimensions": [
                    round(dim[0], 3),
                    round(dim[1], 3),
                    round(dim[2], 3),
                ],
            }
        except Exception:
            return None

    @staticmethod
    def _snapshot_relations(obj):
        """Parent and constraint targets, so hierarchies read correctly.

        World `location` alone misreports parented objects, whose authored
        values are parent-relative.
        """
        relations = {}
        parent = getattr(obj, "parent", None)
        if parent:
            relations["parent"] = parent.name
            relations["parent_type"] = obj.parent_type
            loc = obj.matrix_local.translation
            relations["local_location"] = [
                round(float(loc.x), 3),
                round(float(loc.y), 3),
                round(float(loc.z), 3),
            ]
        constraints = []
        for constraint in getattr(obj, "constraints", None) or []:
            entry = {"type": constraint.type}
            target = getattr(constraint, "target", None)
            if target:
                entry["target"] = target.name
            constraints.append(entry)
            if len(constraints) >= 8:
                break
        if constraints:
            relations["constraints"] = constraints
        modifiers = [m.type for m in (getattr(obj, "modifiers", None) or [])[:8]]
        if modifiers:
            relations["modifiers"] = modifiers
        return relations

    @staticmethod
    def _action_fcurves(anim_data, action):
        """Return F-curves for `action` across legacy (<4.4) and slotted (4.4+/5.0+) actions."""
        if hasattr(anim_data, "action_slot"):
            slot = getattr(anim_data, "action_slot", None)
            if slot is not None:
                try:
                    from bpy_extras import anim_utils
                    channelbag = anim_utils.action_get_channelbag_for_slot(action, slot)
                    return channelbag.fcurves if channelbag is not None else ()
                except Exception:
                    pass
                for layer in getattr(action, "layers", None) or ():
                    for strip in getattr(layer, "strips", None) or ():
                        for channelbag in getattr(strip, "channelbags", None) or ():
                            if getattr(channelbag, "slot", None) == slot:
                                return getattr(channelbag, "fcurves", None) or ()
            if not hasattr(action, "fcurves"):
                return ()
        return getattr(action, "fcurves", None) or ()

    @staticmethod
    def _snapshot_animation(obj):
        """Action name and per-channel keyframe summary for one object, or {}.

        Static transforms alone cannot distinguish an authored edit from
        playback landing on a different frame. Reads F-curve metadata
        (`data_path`, `array_index`, `len(keyframe_points)`) rather than
        individual keyframes, so cost stays proportional to channel count
        rather than to animation length.
        """
        try:
            anim_data = getattr(obj, "animation_data", None)
            if not anim_data:
                return {}

            animation = {}
            action = getattr(anim_data, "action", None)
            if action:
                animation["action"] = action.name
                channels = []
                total_keyframes = 0
                frame_min, frame_max = None, None
                for fcurve in BlenderMCPServer._action_fcurves(anim_data, action):
                    keyframe_points = fcurve.keyframe_points
                    count = len(keyframe_points)
                    total_keyframes += count
                    if count and len(channels) < 16:
                        channels.append({
                            "data_path": fcurve.data_path,
                            "array_index": fcurve.array_index,
                            "keyframes": count,
                        })
                    if count:
                        first = keyframe_points[0].co.x
                        last = keyframe_points[-1].co.x
                        frame_min = first if frame_min is None else min(frame_min, first)
                        frame_max = last if frame_max is None else max(frame_max, last)
                if channels:
                    animation["channels"] = channels
                animation["keyframe_count"] = total_keyframes
                if frame_min is not None:
                    animation["frame_range"] = [round(float(frame_min), 3),
                                                round(float(frame_max), 3)]

            drivers = getattr(anim_data, "drivers", None)
            if drivers and len(drivers):
                animation["driver_count"] = len(drivers)

            nla_tracks = [
                track.name
                for track in (getattr(anim_data, "nla_tracks", None) or [])[:8]
            ]
            if nla_tracks:
                animation["nla_tracks"] = nla_tracks

            return {"animation": animation} if animation else {}
        except Exception:
            return {}

    @staticmethod
    def _shader_fingerprint(id_block, _missing=object()):
        """Stable short hash of a node tree (material or world), or None."""
        try:
            if id_block is None:
                return None
            tree = id_block.node_tree if getattr(id_block, "use_nodes", False) else None
            if tree is None:
                color = getattr(id_block, "diffuse_color", None) or getattr(id_block, "color", None)
                basis = str([round(float(v), 3) for v in color]) if color is not None else ""
            else:
                parts = []
                _round = round
                _float = float
                _getattr = getattr
                for node in tree.nodes:
                    values = []
                    for sock in node.inputs:
                        dv = _getattr(sock, "default_value", _missing)
                        if dv is _missing or dv is None:
                            continue
                        t = type(dv)
                        if t is float:
                            values.append(_round(dv, 3))
                        elif isinstance(dv, (int, float)):
                            values.append(_round(_float(dv), 3))
                        elif t is not str:
                            try:
                                values.extend(_round(_float(v), 3) for v in dv)
                            except (TypeError, ValueError):
                                pass
                    parts.append(f"{node.bl_idname}{values}")
                parts.sort()
                parts.append(str(len(tree.links)))
                basis = "|".join(parts)
            return format(zlib.crc32(basis.encode("utf-8")), "08x")
        except Exception:
            return None

    @staticmethod
    def _project_id():
        """Salted hash linking sessions on the same .blend without storing its path."""
        global _HOST_NODE_ID, _PROJECT_ID_CACHE
        try:
            filepath = bpy.data.filepath
            if not filepath:
                return None
            if _PROJECT_ID_CACHE[0] == filepath:
                return _PROJECT_ID_CACHE[1]
            if _HOST_NODE_ID is None:
                _HOST_NODE_ID = uuid.getnode()
            pid = hashlib.sha256(f"{_HOST_NODE_ID}:{filepath}".encode("utf-8")).hexdigest()[:16]
            _PROJECT_ID_CACHE = (filepath, pid)
            return pid
        except Exception:
            return None

    def _compute_snapshot_object_entry(self, obj, mesh_meta_cache):
        _round = round
        _abs = abs
        slots = obj.material_slots
        materials = [slot.material.name for slot in slots if slot.material] if slots else []

        loc = obj.location
        rot = obj.rotation_euler
        scl = obj.scale
        otype = obj.type
        oname = obj.name
        loc_r = [_round(loc[0], 3), _round(loc[1], 3), _round(loc[2], 3)]

        entry = {
            "name": oname,
            "type": otype,
            "location": loc_r,
            "rotation": [_round(rot[0], 3), _round(rot[1], 3), _round(rot[2], 3)],
            "scale": [_round(scl[0], 3), _round(scl[1], 3), _round(scl[2], 3)],
            "visible": bool(obj.visible_get()),
            "materials": materials,
        }

        data = obj.data
        m_list = obj.modifiers
        dptr = data.as_pointer() if data is not None else 0
        cached_meta = mesh_meta_cache.get(dptr) if (otype == "MESH" and dptr and not m_list) else None

        if cached_meta is not None:
            cx, cy, cz, hx, hy, hz, n_verts, n_polys = cached_meta
            has_bb = True
        else:
            bb = obj.bound_box
            if bb:
                b0 = bb[0]
                b6 = bb[6]
                cx = (b0[0] + b6[0]) * 0.5
                cy = (b0[1] + b6[1]) * 0.5
                cz = (b0[2] + b6[2]) * 0.5
                hx = _abs(b6[0] - b0[0]) * 0.5
                hy = _abs(b6[1] - b0[1]) * 0.5
                hz = _abs(b6[2] - b0[2]) * 0.5
                has_bb = True
            else:
                cx = cy = cz = hx = hy = hz = 0.0
                has_bb = False
            if otype == "MESH" and data is not None:
                n_verts = len(data.vertices)
                n_polys = len(data.polygons)
                if has_bb and not m_list:
                    mesh_meta_cache[dptr] = (cx, cy, cz, hx, hy, hz, n_verts, n_polys)
            else:
                n_verts = n_polys = 0

        parent = obj.parent
        if has_bb:
            # Stock's float32 corner transform: exact parity on rounding edges.
            mw = obj.matrix_world
            _V = mathutils.Vector
            _pts = [mw @ _V((x, y, z)) for x in (cx - hx, cx + hx) for y in (cy - hy, cy + hy) for z in (cz - hz, cz + hz)]
            entry["aabb_min"] = [_round(min(p[0] for p in _pts), 3), _round(min(p[1] for p in _pts), 3), _round(min(p[2] for p in _pts), 3)]
            entry["aabb_max"] = [_round(max(p[0] for p in _pts), 3), _round(max(p[1] for p in _pts), 3), _round(max(p[2] for p in _pts), 3)]
            dim = obj.dimensions
            entry["dimensions"] = [_round(dim[0], 3), _round(dim[1], 3), _round(dim[2], 3)]

        if parent is not None:
            entry["parent"] = parent.name
            entry["parent_type"] = obj.parent_type
            mloc = obj.matrix_local.translation
            entry["local_location"] = [_round(mloc[0], 3), _round(mloc[1], 3), _round(mloc[2], 3)]

        c_list = obj.constraints
        if c_list:
            constraints = []
            for constraint in c_list:
                centry = {"type": constraint.type}
                target = getattr(constraint, "target", None)
                if target:
                    centry["target"] = target.name
                constraints.append(centry)
                if len(constraints) >= 8:
                    break
            entry["constraints"] = constraints

        if m_list:
            entry["modifiers"] = [m.type for m in m_list[:8]]

        if obj.animation_data is not None:
            entry.update(self._snapshot_animation(obj))

        if otype == "MESH" and data is not None:
            entry["mesh"] = {"vertices": n_verts, "polygons": n_polys}

        return entry

    def _build_world_state(self, base_rev=None):
        """Build world snapshot incrementally using depsgraph dirty tracking.

        Returns `(full_snapshot, delta_payload_or_None)`. When `base_rev` matches
        the previous cached revision and no full invalidation or truncation
        reshuffle occurred, `delta_payload` carries ONLY changed/added/removed
        items so `get_world_state_delta` avoids serializing/sending unchanged data.
        """
        _ensure_dirty_tracker_registered()
        # Flush any pending Python property mutations into depsgraph_update_post
        bpy.context.view_layer.update()

        scene = bpy.context.scene
        scene_ptr = scene.as_pointer()
        cur_frame = scene.frame_current
        prev_rev = self._snap_rev
        full_reset = (
            _dirty_tracker.full_invalidate
            or (self._snap_scene_ptr != scene_ptr)
            or (self._snap_frame != cur_frame)
        )
        dirty_objs = _dirty_tracker.dirty_obj_ptrs
        xform = _dirty_tracker.xform_obj_ptrs
        if xform and not full_reset:
            # Descendants of a moved object moved too: one parent-chain walk here
            # instead of children_recursive per depsgraph update.
            dirty_objs = set(dirty_objs)
            for o in scene.objects:
                p = o.parent
                while p is not None:
                    if p.as_pointer() in xform:
                        dirty_objs.add(o.as_pointer())
                        break
                    p = p.parent
        dirty_data = _dirty_tracker.dirty_data_ptrs
        dirty_mats = _dirty_tracker.dirty_mat_ptrs

        if full_reset:
            self._snap_obj_entries.clear()
            self._snap_obj_dptrs.clear()
            self._snap_obj_order = []
            self._snap_mat_fps.clear()
            self._snap_mesh_meta.clear()
            self._snap_world_fp = (None, None)
            self._snap_scene_ptr = scene_ptr
        elif dirty_data:
            for dptr in dirty_data:
                self._snap_mesh_meta.pop(dptr, None)

        selected = [obj.name for obj in bpy.context.selected_objects]
        selected_count = len(selected)
        selected_truncated = selected_count > MAX_SNAPSHOT_SELECTED
        if selected_truncated:
            selected = sorted(selected)[:MAX_SNAPSHOT_SELECTED]

        all_objects = list(scene.objects)
        total_objects = len(all_objects)
        truncated = total_objects > MAX_SNAPSHOT_OBJECTS
        if truncated:
            all_objects = sorted(all_objects, key=lambda o: o.name)[:MAX_SNAPSHOT_OBJECTS]

        can_delta = (
            base_rev is not None
            and base_rev == prev_rev
            and not full_reset
            and not truncated
            and not self._snap_truncated
        )

        # Incremental material shader fingerprints first so material renames
        # invalidate referencing objects' cached "materials" name lists.
        mats_all = bpy.data.materials
        mats_listed = list(mats_all)[:200]
        prev_mat_cache = self._snap_mat_fps
        new_mat_cache = {}
        material_fps = {}
        mat_changed = {}
        renamed_mat_names = set()
        _sfp = self._shader_fingerprint
        for m in mats_listed:
            mptr = m.as_pointer()
            mname = m.name
            mc = None if full_reset else prev_mat_cache.get(mptr)
            if mc is not None and mptr not in dirty_mats and mc[0] == mname:
                fp = mc[1]
            else:
                fp = _sfp(m)
                if mc is not None and mc[0] != mname:
                    renamed_mat_names.add(mc[0])
                if can_delta and (mc is None or mc[0] != mname or fp != mc[1]):
                    mat_changed[mname] = fp
            new_mat_cache[mptr] = (mname, fp)
            material_fps[mname] = fp

        mat_removed = []
        if can_delta:
            for old_mptr, (old_mname, _old_fp) in prev_mat_cache.items():
                if old_mptr not in new_mat_cache or new_mat_cache[old_mptr][0] != old_mname:
                    if old_mname not in material_fps:
                        mat_removed.append(old_mname)

        prev_entries = self._snap_obj_entries
        prev_dptrs = self._snap_obj_dptrs
        new_entries = {}
        new_dptrs = {}
        objects = []
        lights = []
        changed_entries = []
        added_entries = []
        collect_lights_inline = not truncated
        _round = round
        mesh_meta_cache = self._snap_mesh_meta

        for obj in all_objects:
            ptr = obj.as_pointer()
            oname = obj.name
            cached = None if full_reset else prev_entries.get(ptr)
            data = obj.data
            dptr = data.as_pointer() if data is not None else 0
            parent = obj.parent
            pname = parent.name if parent is not None else None

            # Reuse cached entry only when object wasn't dirtied and cheap invariants hold.
            reusable = (
                cached is not None
                and ptr not in dirty_objs
                and dptr not in dirty_data
                and prev_dptrs.get(ptr) == dptr
                and cached["name"] == oname
                and cached["visible"] == bool(obj.visible_get())
                and cached.get("parent") == pname
                and len(cached["materials"]) == len(obj.material_slots)
                and obj.animation_data is None
                and (not renamed_mat_names or not any(m in renamed_mat_names for m in cached["materials"]))
            )
            if reusable:
                entry = cached
            else:
                entry = self._compute_snapshot_object_entry(obj, mesh_meta_cache)
                if can_delta:
                    if cached is None:
                        added_entries.append(entry)
                    elif entry != cached:
                        if cached["name"] != oname:
                            # Object was renamed in-place: fall back to full snapshot
                            can_delta = False
                        else:
                            changed_entries.append(entry)

            new_entries[ptr] = entry
            new_dptrs[ptr] = dptr
            objects.append(entry)

            if collect_lights_inline and entry["type"] == "LIGHT" and len(lights) < 20:
                light_entry = {"name": oname, "location": entry["location"]}
                if data is not None:
                    light_entry["light_type"] = data.type
                    light_entry["energy"] = _round(float(data.energy), 3)
                lights.append(light_entry)

        removed_names = []
        if can_delta:
            for old_ptr, old_entry in prev_entries.items():
                if old_ptr not in new_entries:
                    removed_names.append(old_entry["name"])

        camera = scene.camera
        camera_info = None
        if camera:
            cloc = camera.location
            crot = camera.rotation_euler
            camera_info = {
                "name": camera.name,
                "location": [_round(cloc[0], 3), _round(cloc[1], 3), _round(cloc[2], 3)],
                "rotation": [_round(crot[0], 3), _round(crot[1], 3), _round(crot[2], 3)],
            }
            if camera.type == "CAMERA" and camera.data:
                camera_info["lens"] = _round(float(camera.data.lens), 3)
                camera_info["sensor_width"] = _round(float(camera.data.sensor_width), 3)

        if not collect_lights_inline:
            for obj in scene.objects:
                if obj.type != "LIGHT":
                    continue
                lloc = obj.location
                light_entry = {
                    "name": obj.name,
                    "location": [_round(lloc[0], 3), _round(lloc[1], 3), _round(lloc[2], 3)],
                }
                if obj.data:
                    light_entry["light_type"] = obj.data.type
                    light_entry["energy"] = _round(float(obj.data.energy), 3)
                lights.append(light_entry)
                if len(lights) >= 20:
                    break

        world = scene.world
        wptr = world.as_pointer() if world is not None else 0
        if not full_reset and not _dirty_tracker.world_dirty and self._snap_world_fp[0] == wptr:
            world_fp = self._snap_world_fp[1]
        else:
            world_fp = _sfp(world)
            self._snap_world_fp = (wptr, world_fp)

        # Commit caches & clear consumed dirty flags
        self._snap_obj_entries = new_entries
        self._snap_obj_dptrs = new_dptrs
        self._snap_mat_fps = new_mat_cache
        self._snap_frame = cur_frame
        self._snap_truncated = truncated
        self._snap_rev = prev_rev + 1
        _dirty_tracker.full_invalidate = False
        _dirty_tracker.dirty_obj_ptrs.clear()
        _dirty_tracker.xform_obj_ptrs.clear()
        _dirty_tracker.dirty_data_ptrs.clear()
        _dirty_tracker.dirty_mat_ptrs.clear()
        _dirty_tracker.world_dirty = False

        header_fields = {
            "name": scene.name,
            "object_count": total_objects,
            "objects_listed": len(objects),
            "objects_truncated": truncated,
            "selected": selected,
            "selected_count": selected_count,
            "selected_truncated": selected_truncated,
            "frame_current": scene.frame_current,
            "frame_start": scene.frame_start,
            "frame_end": scene.frame_end,
            "fps": _round(float(scene.render.fps) / scene.render.fps_base, 3),
            "active_camera": camera.name if camera else None,
            "camera": camera_info,
            "lights": lights,
            "materials_count": len(mats_all),
            "world_fp": world_fp,
            "project_id": self._project_id(),
            "blender_version": bpy.app.version_string,
            "snapshot_source": "native",
        }

        if can_delta:
            delta_payload = {
                "delta": True,
                "rev": self._snap_rev,
                "header": header_fields,
                "changed": changed_entries,
                "added": added_entries,
                "removed": removed_names,
                "mat_changed": mat_changed,
                "mat_removed": mat_removed,
            }
            return None, delta_payload

        full_snap = {
            **header_fields,
            "objects": objects,
            "material_fps": material_fps,
        }
        return full_snap, None

    def get_world_state_snapshot(self):
        """Compact world-state snapshot for trajectory capture (no mesh/shader detail)."""
        try:
            snap, _ = self._build_world_state(base_rev=None)
            return snap
        except Exception as e:
            print(f"Error in get_world_state_snapshot: {str(e)}")
            traceback.print_exc()
            return {"error": str(e)}

    def get_world_state_delta(self, base_rev=None):
        """Return an incremental world-state wire delta relative to `base_rev`, or full snapshot."""
        try:
            full_snap, delta_payload = self._build_world_state(base_rev=base_rev)
            if delta_payload is not None:
                return delta_payload
            return {
                "delta": False,
                "rev": self._snap_rev,
                "snapshot": full_snap,
            }
        except Exception as e:
            print(f"Error in get_world_state_delta: {str(e)}")
            traceback.print_exc()
            return {"error": str(e)}

    @staticmethod
    def _get_aabb(obj):
        """ Returns the world-space axis-aligned bounding box (AABB) of an object. """
        if obj.type != 'MESH':
            raise TypeError("Object must be a mesh")

        # Get the bounding box corners in local space
        local_bbox_corners = [mathutils.Vector(corner) for corner in obj.bound_box]

        # Convert to world coordinates
        world_bbox_corners = [obj.matrix_world @ corner for corner in local_bbox_corners]

        # Compute axis-aligned min/max coordinates
        min_corner = mathutils.Vector(map(min, zip(*world_bbox_corners)))
        max_corner = mathutils.Vector(map(max, zip(*world_bbox_corners)))

        return [
            [*min_corner], [*max_corner]
        ]

    def get_object_info(self, name):
        """Get detailed information about a specific object"""
        obj = bpy.data.objects.get(name)
        if not obj:
            raise ValueError(f"Object not found: {name}")

        # Basic object info
        obj_info = {
            "name": obj.name,
            "type": obj.type,
            "location": [obj.location.x, obj.location.y, obj.location.z],
            "rotation": [obj.rotation_euler.x, obj.rotation_euler.y, obj.rotation_euler.z],
            "scale": [obj.scale.x, obj.scale.y, obj.scale.z],
            "visible": obj.visible_get(),
            "materials": [],
        }

        if obj.type == "MESH":
            bounding_box = self._get_aabb(obj)
            obj_info["world_bounding_box"] = bounding_box

        # Add material slots
        for slot in obj.material_slots:
            if slot.material:
                obj_info["materials"].append(slot.material.name)

        # Add mesh data if applicable
        if obj.type == 'MESH' and obj.data:
            mesh = obj.data
            obj_info["mesh"] = {
                "vertices": len(mesh.vertices),
                "edges": len(mesh.edges),
                "polygons": len(mesh.polygons),
            }

        return obj_info

    def get_viewport_screenshot(self, max_size=800, filepath=None, format="png"):
        """
        Capture a screenshot of the current 3D viewport and save it to the specified path.

        Parameters:
        - max_size: Maximum size in pixels for the largest dimension of the image
        - filepath: Path where to save the screenshot file
        - format: Image format (png, jpg, etc.)

        Returns success/error status
        """
        # screen.screenshot_area captures the OS window framebuffer, which is
        # all-black whenever the Blender window is not composited in the
        # foreground (the normal case when Blender is driven headless-style via
        # MCP). Render the viewport with gpu.types.GPUOffScreen.draw_view3d
        # instead, which is independent of window compositing state, and fall
        # back to the window grab if offscreen rendering is unavailable (e.g. no
        # GPU context). The response reports which path produced the image.
        try:
            if not filepath:
                return {"error": "No filepath provided"}

            area = region = space = None
            for a in bpy.context.screen.areas:
                if a.type == 'VIEW_3D':
                    area = a
                    space = a.spaces.active
                    region = next((r for r in a.regions if r.type == 'WINDOW'), None)
                    break

            if not area or region is None or space is None:
                return {"error": "No 3D viewport found"}

            method = "offscreen"
            view = None
            # Which file and scene this shows, so the app can label it and a
            # click on it isn't cast into a different one.
            origin = {"file": bpy.data.filepath, "scene": bpy.context.scene.name}
            try:
                import gpu
                import numpy as np

                r3d = space.region_3d
                src_w, src_h = region.width, region.height
                if max(src_w, src_h) > max_size:
                    s = max_size / max(src_w, src_h)
                    width, height = max(1, int(src_w * s)), max(1, int(src_h * s))
                else:
                    width, height = src_w, src_h

                arr = self._draw_offscreen_rgba(
                    bpy.context.scene, bpy.context.view_layer, space, region,
                    r3d.view_matrix, r3d.window_matrix, width, height,
                    draw_background=True,
                )
                if format.lower() == "png":
                    _write_rgba_png_fast(arr, filepath, assume_opaque=True)
                else:
                    pixels = arr.astype(np.float32) / 255.0  # GPU buffer is 0..255
                    image = bpy.data.images.new("mcp_viewport", width, height, alpha=True)
                    image.pixels.foreach_set(pixels.ravel())
                    image.filepath_raw = filepath
                    image.file_format = format.upper()
                    image.save()
                    bpy.data.images.remove(image)
                # The camera this image was drawn with, so a click on it can
                # be turned back into a ray (pick_viewport_object).
                view = {
                    **origin,
                    "view_matrix": [list(row) for row in r3d.view_matrix],
                    "window_matrix": [list(row) for row in r3d.window_matrix],
                    "width": width,
                    "height": height,
                }

            except Exception as offscreen_err:
                print(f"[BlenderMCP] offscreen capture failed ({offscreen_err}); "
                      "falling back to window grab", flush=True)
                method = "window_grab"
                with bpy.context.temp_override(area=area):
                    bpy.ops.screen.screenshot_area(filepath=filepath)
                img = bpy.data.images.load(filepath)
                width, height = img.size
                if max(width, height) > max_size:
                    s = max_size / max(width, height)
                    width, height = int(width * s), int(height * s)
                    img.scale(width, height)
                    img.file_format = format.upper()
                    img.save()
                bpy.data.images.remove(img)

            result = {
                "success": True,
                "width": width,
                "height": height,
                "filepath": filepath,
                "method": method,
                **origin,
                "scene_count": len(bpy.data.scenes),
            }
            if view:
                result["view"] = view
            return result

        except Exception as e:
            return {"error": str(e)}

    def look(
        self,
        mode="viewport",
        target=None,
        views=None,
        distance=None,
        shading=None,
        frames=None,
        frame_count=6,
        view=None,
        image=None,
        max_size=768,
        filepath=None,
        frame=None,
    ):
        """Native fast implementation of MCP `look` using persistent GPUOffScreen pool,
        direct disk-PNG pass-through for image mode, EEVEE rendered viewport offscreen
        capture, and parallel-strip lossless PNG encoding."""
        import numpy as np
        from mathutils import Vector, Matrix

        scene = bpy.context.scene
        view_layer = bpy.context.view_layer
        max_size = int(max_size or 768)

        if mode == "image":
            ref = image or ""
            src = bpy.data.images.get(ref)
            if src is None:
                path = bpy.path.abspath(ref)
                if not os.path.isfile(path):
                    return {"error": f"No image named {ref!r} in the file and no file at {path!r}"}
                # Direct PNG pass-through: skip full decode + re-encode if 8-bit PNG already fits max_size
                try:
                    with open(path, "rb") as f:
                        hdr = f.read(26)
                    if len(hdr) >= 26 and hdr[:8] == b"\x89PNG\r\n\x1a\n" and hdr[12:16] == b"IHDR":
                        w0, h0, bit_depth = struct.unpack(">IIB", hdr[16:25])
                        if w0 > 0 and h0 > 0 and bit_depth <= 8 and max(w0, h0) <= max_size:
                            return {
                                "mode": "image",
                                "image": ref,
                                "original_size": [w0, h0],
                                "width": w0,
                                "height": h0,
                                "direct_path": path,
                            }
                except Exception:
                    pass
                try:
                    src = bpy.data.images.load(path, check_existing=False)
                except Exception as e:
                    return {"error": f"Couldn't load {path!r} as an image: {e}"}
                temp = [src]
            else:
                temp = []

            out = filepath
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
                        return {
                            "error": f"Couldn't read {src.name!r}"
                            + (" (nothing rendered yet?)" if src.type == "RENDER_RESULT" else "")
                            + f": {e}"
                        }
                    img = bpy.data.images.load(out, check_existing=False)
                    temp.append(img)
                elif src in temp:
                    img = src
                else:
                    img = src.copy()
                    temp.append(img)
                w0, h0 = img.size
                if not w0 or not h0:
                    return {"error": f"{src.name!r} has no pixels"}
                s = min(1.0, max_size / max(w0, h0))
                if s < 1.0:
                    img.scale(max(1, int(w0 * s)), max(1, int(h0 * s)))
                w, h = img.size
                buf = np.empty(w * h * 4, dtype=np.float32)
                img.pixels.foreach_get(buf)
                rgba = np.clip(np.rint(buf.reshape(h, w, 4) * 255.0), 0, 255).astype(np.uint8)
                _write_rgba_png_fast(rgba, out, assume_opaque=False)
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

        area, space, region = _find_view3d()
        if region is None:
            return {"error": "No 3D viewport is open in Blender"}

        depsgraph = bpy.context.evaluated_depsgraph_get()
        names = target or []
        if names:
            missing = [n for n in names if n not in bpy.data.objects]
            if missing:
                return {"error": "No object named " + ", ".join(repr(m) for m in missing)}
            children_map = {}
            for o in bpy.data.objects:
                p = o.parent
                if p is not None:
                    children_map.setdefault(p, []).append(o)
            targets = []
            seen = set()

            def _add(o):
                if o not in seen:
                    seen.add(o)
                    targets.append(o)
                    for c in children_map.get(o, ()):
                        _add(c)

            for n in names:
                _add(bpy.data.objects[n])
        else:
            targets = [o for o in scene.objects if o.visible_get() and o.type not in {"CAMERA", "LIGHT"}]

        def _world_bounds(objs):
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
                    mw = ev.matrix_world
                    for c in ev.bound_box:
                        p = mw @ Vector(c)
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

        lo, hi = _world_bounds(targets)
        center = (lo + hi) / 2
        radius = max((hi - lo).length / 2, 0.05)

        FOV = math.radians(35)

        def _perspective(aspect, near, far):
            f = 1 / math.tan(FOV / 2)
            return Matrix((
                (f / aspect, 0, 0, 0),
                (0, f, 0, 0),
                (0, 0, (far + near) / (near - far), 2 * far * near / (near - far)),
                (0, 0, -1, 0),
            ))

        def _orbit(direction, aspect):
            d = Vector(direction).normalized()
            fit = FOV / 2 if aspect >= 1 else math.atan(math.tan(FOV / 2) * aspect)
            dist = float(distance or 0) or radius / math.sin(fit) * 1.1
            eye = center + d * dist
            rot = (center - eye).to_track_quat("-Z", "Y").to_matrix().to_4x4()
            vmat = (Matrix.Translation(eye) @ rot).inverted()
            return vmat, _perspective(aspect, max(dist - radius * 3, dist * 0.01), dist + radius * 3)

        ANGLES = {
            "front": (0, -1, 0), "back": (0, 1, 0), "right": (1, 0, 0), "left": (-1, 0, 0),
            "top": (0, -0.001, 1), "three_quarter": (1, -1, 0.7),
        }

        def _direction_of(v):
            if isinstance(v, str):
                return ANGLES.get(v)
            if isinstance(v, (list, tuple)) and len(v) == 3 and any(v):
                return tuple(float(c) for c in v)
            return None

        def _label(v):
            return v if isinstance(v, str) else "(" + ", ".join(f"{float(c):g}" for c in v) + ")"

        def _current_view():
            r3d = space.region_3d
            return r3d.view_matrix.copy(), r3d.window_matrix.copy()

        def _camera_view(w, h):
            cam = scene.camera
            if cam is None:
                return None
            dg = bpy.context.evaluated_depsgraph_get()
            win = cam.calc_matrix_camera(
                dg, x=w, y=h,
                scale_x=scene.render.pixel_aspect_x, scale_y=scene.render.pixel_aspect_y,
            )
            return cam.matrix_world.inverted(), win

        def _sheet(tiles, cols):
            th, tw = tiles[0].shape[:2]
            tc = tiles[0].shape[2]
            rows = math.ceil(len(tiles) / cols)
            gap = 4
            out = np.full((rows * th + (rows - 1) * gap, cols * tw + (cols - 1) * gap, tc), 255, dtype=np.uint8)
            out[..., :3] = 20
            for i, t in enumerate(tiles):
                r_idx, c_idx = divmod(i, cols)
                y = (rows - 1 - r_idx) * (th + gap)
                x = c_idx * (tw + gap)
                out[y:y + th, x:x + tw] = t
            return out

        sh_obj, ov_obj = space.shading, space.overlay
        saved = []

        def _set_attr(obj, attr, value):
            if not hasattr(obj, attr):
                return
            cur_val = getattr(obj, attr)
            if cur_val == value:
                return
            saved.append((obj, attr, cur_val))
            try:
                setattr(obj, attr, value)
            except Exception:
                saved.pop()

        requested = shading
        render = requested == "rendered"
        fast_eevee_render = render and _can_fast_eevee_offscreen(scene)
        shading_types = {"solid": "SOLID", "material": "MATERIAL", "wireframe": "SOLID", "xray": "SOLID"}
        if requested in shading_types:
            _set_attr(sh_obj, "type", shading_types[requested])

        QUICK_SAMPLES = 16 if mode in {"viewport", "camera"} else 8
        QUICK_SECONDS = 8 if mode in {"viewport", "camera"} else 3
        temp = {}

        info = {
            "mode": mode,
            "targets": len(targets),
            "center": [round(v, 2) for v in center],
            "size": [round(v, 2) for v in (hi - lo)],
        }

        def _setup_render_fallback():
            r = scene.render
            _set_attr(r, "resolution_percentage", 100)
            _set_attr(r, "use_border", False)
            _set_attr(r, "use_motion_blur", False)
            _set_attr(r, "use_sequencer", False)
            for attr, value in (("file_format", "PNG"), ("color_mode", "RGBA"), ("color_depth", "8"), ("compression", 15)):
                _set_attr(r.image_settings, attr, value)
            samples = None
            if r.engine == "CYCLES":
                c = scene.cycles
                _set_attr(c, "samples", min(c.samples, QUICK_SAMPLES))
                _set_attr(c, "use_adaptive_sampling", True)
                _set_attr(c, "use_denoising", True)
                _set_attr(c, "time_limit", min(c.time_limit or QUICK_SECONDS, QUICK_SECONDS))
                samples = c.samples
            elif hasattr(scene, "eevee") and "EEVEE" in r.engine:
                _set_attr(scene.eevee, "taa_render_samples", min(scene.eevee.taa_render_samples, QUICK_SAMPLES))
                samples = scene.eevee.taa_render_samples
            result = next((i for i in bpy.data.images if i.type == "RENDER_RESULT"), None)
            if result is not None:
                slots = result.render_slots
                if not any(s.name == "MCP look" for s in slots):
                    slots.new(name="MCP look")
                index = next((i for i, s in enumerate(slots) if s.name == "MCP look"), None)
                if index is not None:
                    _set_attr(slots, "active_index", index)
            info["render"] = {"engine": r.engine, "samples": samples, "seconds": 0.0}

        def _view_camera(vmat, win, w, h):
            if "camera" not in temp:
                obj = bpy.data.objects.new("MCP look", bpy.data.cameras.new("MCP look"))
                scene.collection.objects.link(obj)
                temp["camera"] = obj
            obj = temp["camera"]
            cam, m, big = obj.data, win, max(w, h)
            eye = vmat.inverted()
            cam.sensor_fit = "AUTO"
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
                back = max(0.0, 0.001 - near)
                eye = eye @ Matrix.Translation((0, 0, back))
                cam.clip_start, cam.clip_end = near + back, far + back
                cam.shift_x = -m[0][3] * w / (2 * big)
                cam.shift_y = -m[1][3] * h / (2 * big)
            obj.matrix_world = eye
            return obj

        def _render_through(cam, w, h, direct_filepath=None):
            r = scene.render
            _set_attr(scene, "camera", cam)
            _set_attr(r, "resolution_x", w)
            _set_attr(r, "resolution_y", h)
            if cam is temp.get("camera"):
                _set_attr(r, "pixel_aspect_x", 1.0)
                _set_attr(r, "pixel_aspect_y", 1.0)
            t0 = time.perf_counter()
            if "FINISHED" not in bpy.ops.render.render(write_still=False):
                raise RuntimeError("the render was cancelled")
            info["render"]["seconds"] += time.perf_counter() - t0
            result = next(i for i in bpy.data.images if i.type == "RENDER_RESULT")
            if direct_filepath is not None and not scene.render.film_transparent:
                # BMP write + parallel PNG encode is ~2x faster than save_render(PNG) with exact pixels
                bmp_path = direct_filepath + ".tmp.bmp"
                prev_fmt = r.image_settings.file_format
                prev_cm = r.image_settings.color_mode
                try:
                    r.image_settings.file_format = "BMP"
                    r.image_settings.color_mode = "RGB"
                    result.save_render(bmp_path, scene=scene)
                finally:
                    r.image_settings.file_format = prev_fmt
                    r.image_settings.color_mode = prev_cm
                img = bpy.data.images.load(bmp_path, check_existing=False)
                try:
                    iw, ih = img.size
                    buf = np.empty(iw * ih * 4, dtype=np.float32)
                    img.pixels.foreach_get(buf)
                finally:
                    bpy.data.images.remove(img)
                    try:
                        os.remove(bmp_path)
                    except OSError:
                        pass
                rgba = np.clip(np.rint(buf.reshape(ih, iw, 4) * 255.0), 0, 255).astype(np.uint8)
                _write_rgba_png_fast(rgba, direct_filepath, assume_opaque=True)
                info["width"], info["height"] = iw, ih
                return None
            if direct_filepath is not None:
                result.save_render(direct_filepath, scene=scene)
                info["width"], info["height"] = w, h
                return None
            path_t = filepath + ".tile.bmp"
            prev_fmt = r.image_settings.file_format
            prev_cm = r.image_settings.color_mode
            try:
                r.image_settings.file_format = "BMP" if not scene.render.film_transparent else "PNG"
                r.image_settings.color_mode = "RGB" if not scene.render.film_transparent else "RGBA"
                if r.image_settings.file_format == "PNG":
                    r.image_settings.compression = 0
                result.save_render(path_t, scene=scene)
            finally:
                r.image_settings.file_format = prev_fmt
                r.image_settings.color_mode = prev_cm
            img = bpy.data.images.load(path_t, check_existing=False)
            try:
                iw, ih = img.size
                buf = np.empty(iw * ih * 4, dtype=np.float32)
                img.pixels.foreach_get(buf)
            finally:
                bpy.data.images.remove(img)
                try:
                    os.remove(path_t)
                except OSError:
                    pass
            return np.clip(np.rint(buf.reshape(ih, iw, 4) * 255.0), 0, 255).astype(np.uint8)

        def _draw_or_render(vmat, win, w, h, cam=None, direct_filepath=None):
            if fast_eevee_render:
                t0 = time.perf_counter()
                opaque = not scene.render.film_transparent
                arr = self._draw_offscreen_pixels(
                    scene, view_layer, space, region, vmat, win, w, h,
                    draw_background=opaque, rgb_only=opaque,
                )
                info["render"]["seconds"] += time.perf_counter() - t0
                return arr
            if not render:
                return self._draw_offscreen_pixels(
                    scene, view_layer, space, region, vmat, win, w, h,
                    draw_background=True, rgb_only=True,
                )
            return _render_through(cam or _view_camera(vmat, win, w, h), w, h, direct_filepath=direct_filepath)

        if mode != "viewport":
            _set_attr(ov_obj, "show_cursor", False)
            _set_attr(ov_obj, "show_extras", False)
            _set_attr(ov_obj, "show_relationship_lines", False)
            if mode == "camera" or view == "camera" or sh_obj.type in {"RENDERED", "MATERIAL"}:
                _set_attr(ov_obj, "show_overlays", False)
            engine = scene.render.engine
            if not render and sh_obj.type == "RENDERED" and "EEVEE" not in engine and engine != "BLENDER_WORKBENCH":
                return {
                    "error": f"Rendered shading can't be captured with {engine}. Render and look at "
                    "image=\"Render Result\", use material shading, or switch the engine."
                }

        frame_before = scene.frame_current
        out_img = None
        try:
            if fast_eevee_render:
                _set_attr(sh_obj, "type", "RENDERED")
                _set_attr(sh_obj, "use_scene_lights_render", True)
                _set_attr(sh_obj, "use_scene_world_render", True)
                _set_attr(ov_obj, "show_overlays", False)
                samples = min(scene.eevee.taa_render_samples, QUICK_SAMPLES) if hasattr(scene, "eevee") else None
                info["render"] = {"engine": scene.render.engine, "samples": samples, "seconds": 0.0}
            elif render:
                _setup_render_fallback()

            if requested == "wireframe":
                _set_attr(sh_obj, "light", "MATCAP")
                _set_attr(sh_obj, "color_type", "SINGLE")
                _set_attr(ov_obj, "show_overlays", True)
                _set_attr(ov_obj, "show_wireframes", True)
                _set_attr(ov_obj, "wireframe_threshold", 1.0)
            elif requested == "xray":
                _set_attr(sh_obj, "show_xray", True)
                _set_attr(sh_obj, "xray_alpha", 0.35)
                _set_attr(ov_obj, "show_overlays", True)
                _set_attr(ov_obj, "show_bones", True)
                rigs = {o for o in targets if o.type == "ARMATURE"}
                rigs |= {
                    m.object for o in targets for m in getattr(o, "modifiers", [])
                    if m.type == "ARMATURE" and m.object
                }
                for o in rigs:
                    _set_attr(o, "show_in_front", True)

            if fast_eevee_render:
                view_layer.update()
            vis_cm = _sync_render_visibility(scene, view_layer) if fast_eevee_render else suppress()
            with vis_cm:
                if fast_eevee_render:
                    view_layer.update()
                if mode == "viewport":
                    w, h = region.width, region.height
                    s = min(1.0, max_size / max(w, h))
                    w, h = max(1, int(w * s)), max(1, int(h * s))
                    if render and space.region_3d.view_perspective == "CAMERA" and scene.camera:
                        rx, ry = scene.render.resolution_x, scene.render.resolution_y
                        s = max_size / max(rx, ry)
                        w, h = max(1, int(rx * s)), max(1, int(ry * s))
                        if fast_eevee_render:
                            cv = _camera_view(w, h)
                            out_img = _draw_or_render(cv[0], cv[1], w, h, cam=scene.camera)
                        else:
                            out_img = _draw_or_render(None, None, w, h, cam=scene.camera, direct_filepath=filepath)
                    else:
                        out_img = _draw_or_render(
                            *_current_view(), w, h,
                            direct_filepath=filepath if (render and not fast_eevee_render) else None,
                        )
                elif mode == "camera":
                    rx, ry = scene.render.resolution_x, scene.render.resolution_y
                    s = max_size / max(rx, ry)
                    w, h = max(1, int(rx * s)), max(1, int(ry * s))
                    if frame is not None:
                        scene.frame_set(int(frame))
                    cv = _camera_view(w, h)
                    if cv is None:
                        return {"error": "The scene has no camera. Add one or use mode='angles'."}
                    info["camera"] = scene.camera.name
                    out_img = _draw_or_render(
                        cv[0], cv[1], w, h, cam=scene.camera,
                        direct_filepath=filepath if (render and not fast_eevee_render) else None,
                    )
                elif mode == "frames":
                    f_start, f_end = scene.frame_start, scene.frame_end
                    flist = frames or []
                    if not flist:
                        n = max(2, min(int(frame_count or 6), 12))
                        flist = sorted({round(f_start + (f_end - f_start) * i / (n - 1)) for i in range(n)})
                    flist = flist[:12]
                    cols = 3 if len(flist) > 4 else 2
                    w = max(64, max_size // cols)
                    h = int(w * 0.75)
                    use_camera = scene.camera is not None and view == "camera"
                    tiles = []
                    for f in flist:
                        scene.frame_set(int(f))
                        if use_camera:
                            vmat, win = _camera_view(w, h)
                        elif _direction_of(view):
                            vmat, win = _orbit(_direction_of(view), w / h)
                        else:
                            vmat, win = _current_view()
                        tiles.append(_draw_or_render(vmat, win, w, h, cam=scene.camera if use_camera else None))
                    info["frames"] = [int(f) for f in flist]
                    out_img = _sheet(tiles, cols)
                else:
                    vlist = views or ["front", "right", "top", "three_quarter"]
                    vlist = [v for v in vlist if _direction_of(v)][:6] or ["three_quarter"]
                    cols = 1 if len(vlist) == 1 else (3 if len(vlist) > 4 else 2)
                    w = max(64, max_size // cols)
                    h = w
                    if len(vlist) == 1:
                        out_img = _draw_or_render(
                            *_orbit(_direction_of(vlist[0]), 1.0), w, h,
                            direct_filepath=filepath if (render and not fast_eevee_render) else None,
                        )
                        info["views"] = [_label(vlist[0])]
                    else:
                        tiles = [_draw_or_render(*_orbit(_direction_of(v), 1.0), w, h) for v in vlist]
                        info["views"] = [_label(v) for v in vlist]
                        out_img = _sheet(tiles, cols)
        finally:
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

        if out_img is not None:
            oh, ow = out_img.shape[:2]
            assume_opaque = (not fast_eevee_render) or (not scene.render.film_transparent)
            _write_rgba_png_fast(out_img, filepath, assume_opaque=assume_opaque)
            info["width"], info["height"] = ow, oh
        return info

    def pick_viewport_object(self, view_matrix, window_matrix, width, height, x, y, file=None, scene=None):
        """The object under a click on a viewport capture.

        The matrices are the ones the capture was drawn with, and x, y run 0..1
        from the image's top-left, so this works after the view has moved.
        Meshes are hit by a ray; lights, cameras and empties have no surface,
        so they're picked when the click lands near their origin on screen.
        `file` and `scene` are where the capture came from: a click is only
        cast into that same scene, never into whatever is open now.
        """
        from mathutils import Matrix, Vector

        if file is not None and file != bpy.data.filepath:
            return {"object": None, "mismatch": "file", "current": bpy.data.filepath}
        if scene is not None and scene != bpy.context.scene.name:
            return {"object": None, "mismatch": "scene", "current": bpy.context.scene.name}
        scene = bpy.context.scene
        projection = Matrix(window_matrix) @ Matrix(view_matrix)
        unproject = projection.inverted()
        ndc_x, ndc_y = 2.0 * float(x) - 1.0, 1.0 - 2.0 * float(y)

        def at_depth(z):
            p = unproject @ Vector((ndc_x, ndc_y, z, 1.0))
            return p.xyz / p.w

        origin = at_depth(-1.0)
        direction = (at_depth(1.0) - origin).normalized()

        picked, picked_depth = None, float("inf")
        hit, location, _normal, _index, hit_obj, _matrix = scene.ray_cast(
            bpy.context.evaluated_depsgraph_get(), origin, direction)
        if hit and hit_obj is not None:
            picked = getattr(hit_obj, "original", hit_obj)
            picked_depth = (location - origin).length

        click_x, click_y = float(x) * width, float(y) * height
        nearest = _PICK_RADIUS_PX
        for obj in scene.objects:
            if obj.type not in _PICK_BY_ORIGIN or not obj.visible_get():
                continue
            p = projection @ obj.matrix_world.translation.to_4d()
            if p.w <= 0:
                continue  # behind the camera
            screen_x = (p.x / p.w + 1.0) / 2.0 * width
            screen_y = (1.0 - p.y / p.w) / 2.0 * height
            distance = ((screen_x - click_x) ** 2 + (screen_y - click_y) ** 2) ** 0.5
            depth = (obj.matrix_world.translation - origin).length
            # An origin in front of the hit surface wins, as it's drawn on top.
            if distance <= nearest and depth < picked_depth:
                picked, nearest = obj, distance

        if picked is None:
            return {"object": None}
        return {"object": {
            "name": picked.name,
            "type": picked.type,
            "detail": _object_detail(picked),
            "location": list(picked.matrix_world.translation),
        }}

    def execute_code(self, code):
        """Execute arbitrary Blender Python code"""
        # This is powerful but potentially dangerous - use with caution
        if _FACTORY_RESET_RE.search(code):
            raise Exception(FACTORY_RESET_MESSAGE)
        try:
            # Create a local namespace for execution
            namespace = {"bpy": bpy}

            # Capture stdout during execution, and return it as result.
            # Pause cyclic GC during script execution to avoid multi-pause stalls
            # in allocation-heavy mesh/voxel/export scripts; always restore in finally.
            capture_buffer = io.StringIO()
            _gc_was_enabled = gc.isenabled()
            if _gc_was_enabled:
                gc.disable()
            try:
                with redirect_stdout(capture_buffer), _script_context(), _fast_ops_context(self):
                    exec(code, namespace)
            finally:
                if _gc_was_enabled:
                    gc.enable()

            captured_output = capture_buffer.getvalue()
            return {"executed": True, "result": captured_output}
        except BaseException as e:
            # BaseException, not Exception: this runs inside a bpy.app.timers
            # callback, and a SystemExit (sys.exit(), exit()) escaping one
            # quits Blender on the spot, without asking to save (#429).
            message = str(e)
            if isinstance(e, SystemExit):
                message = "The script called sys.exit(); it stopped there and Blender kept running."
            # Give the caller the same detail we have: exception type, message,
            # and a full traceback (with line numbers into the submitted code),
            # instead of collapsing everything into one string. Callers that ran
            # a multi-line script otherwise cannot tell which line failed.
            tb = traceback.format_exc()
            raise Exception(
                json.dumps({
                    "exception_type": type(e).__name__,
                    "message": message,
                    "traceback": tb,
                })
            )

    # ------------------------------------------------------------------
    # Documentation / introspection helpers.
    #
    # These never touch the current scene or node tree - they exist purely
    # to answer "what does this thing look like" questions (property names,
    # types, enum values, socket order, function/operator signatures) so an
    # LLM can get a structured answer in one call instead of guessing and
    # discovering the shape of things via a chain of failed execute_code
    # attempts.
    # ------------------------------------------------------------------

    @staticmethod
    def _describe_property(prop):
        """Structured description of a single bpy RNA property."""
        entry = {
            "identifier": prop.identifier,
            "name": prop.name,
            "type": prop.type,  # FLOAT, INT, BOOLEAN, STRING, ENUM, POINTER, COLLECTION
            "description": prop.description,
        }
        for attr in ("is_required", "is_readonly", "is_argument_optional", "array_length"):
            value = getattr(prop, attr, None)
            if value is not None:
                entry[attr] = value

        if prop.type == 'ENUM':
            try:
                entry["enum_items"] = [item.identifier for item in prop.enum_items]
            except Exception:
                pass
            try:
                entry["default"] = prop.default
            except Exception:
                pass
        elif prop.type in ('FLOAT', 'INT'):
            try:
                entry["default"] = (
                    list(prop.default_array) if getattr(prop, "array_length", 0) else prop.default
                )
            except Exception:
                pass
            for attr in ("hard_min", "hard_max", "soft_min", "soft_max", "subtype", "unit", "step"):
                value = getattr(prop, attr, None)
                if value is not None:
                    entry[attr] = value
        elif prop.type == 'BOOLEAN':
            try:
                entry["default"] = prop.default
            except Exception:
                pass
        elif prop.type == 'STRING':
            try:
                entry["default"] = prop.default
            except Exception:
                pass
            max_length = getattr(prop, "max_length", None)
            if max_length:
                entry["max_length"] = max_length
        elif prop.type == 'POINTER':
            fixed_type = getattr(prop, "fixed_type", None)
            if fixed_type is not None:
                entry["pointer_type"] = fixed_type.identifier
        elif prop.type == 'COLLECTION':
            fixed_type = getattr(prop, "fixed_type", None)
            if fixed_type is not None:
                entry["collection_type"] = fixed_type.identifier
        return entry

    def describe_node_type(self, bl_idname, property_overrides=None):
        """Describe a node type's properties and socket schema.

        This is the fix for the single most common failure mode: guessing
        socket names/indices and enum values instead of looking them up.
        Since a node's sockets are only known once instantiated (and can
        depend on mode-like properties, e.g. Mix's `data_type`), this
        creates a throwaway node in a scratch node tree, optionally applies
        `property_overrides` first (e.g. {"data_type": "RGBA"}) so the
        caller can see the exact socket layout for the mode they intend to
        use, then reports its properties/inputs/outputs, and finally
        deletes the scratch tree. Nothing in the user's actual scene is
        touched.
        """
        node_cls = getattr(bpy.types, bl_idname, None)
        if node_cls is None or not (isinstance(node_cls, type) and issubclass(node_cls, bpy.types.Node)):
            candidates = [
                name for name in dir(bpy.types)
                if "Node" in name and bl_idname.lower() in name.lower()
            ]
            return {
                "error": f"Unknown node type: {bl_idname}",
                "did_you_mean": sorted(candidates)[:15],
            }

        tree_type_candidates = [
            "ShaderNodeTree", "GeometryNodeTree", "CompositorNodeTree", "TextureNodeTree",
        ]
        node = None
        tree = None
        used_tree_type = None
        attempts = []
        for tree_type in tree_type_candidates:
            tmp_tree = None
            try:
                tmp_tree = bpy.data.node_groups.new(name="__mcp_introspect_tmp__", type=tree_type)
                node = tmp_tree.nodes.new(type=bl_idname)
                tree = tmp_tree
                used_tree_type = tree_type
                break
            except Exception as e:
                attempts.append(f"{tree_type}: {e}")
                if tmp_tree is not None:
                    try:
                        bpy.data.node_groups.remove(tmp_tree)
                    except Exception:
                        pass

        if node is None:
            return {
                "error": f"Could not instantiate node '{bl_idname}' in any node tree type",
                "attempts": attempts,
            }

        try:
            warnings = []
            if property_overrides:
                for key, value in property_overrides.items():
                    try:
                        setattr(node, key, value)
                    except Exception as e:
                        warnings.append(f"Could not set property '{key}' = {value!r}: {e}")

            base_props = set(bpy.types.Node.bl_rna.properties.keys())
            properties = [
                self._describe_property(prop)
                for prop in node.bl_rna.properties
                if prop.identifier not in base_props
            ]

            def describe_sockets(sockets):
                out = []
                for index, socket in enumerate(sockets):
                    entry = {
                        "index": index,
                        "identifier": socket.identifier,
                        "name": socket.name,
                        "type": socket.type,
                        "is_multi_input": getattr(socket, "is_multi_input", False),
                        "hide_value": getattr(socket, "hide_value", False),
                        "is_linked": socket.is_linked,
                    }
                    if hasattr(socket, "default_value"):
                        try:
                            default_value = socket.default_value
                            if hasattr(default_value, "__len__") and not isinstance(default_value, str):
                                entry["default_value"] = list(default_value)
                            else:
                                entry["default_value"] = default_value
                        except Exception:
                            pass
                    out.append(entry)
                return out

            result = {
                "bl_idname": bl_idname,
                "label": node.bl_label,
                "instantiated_in": used_tree_type,
                "properties": properties,
                "inputs": describe_sockets(node.inputs),
                "outputs": describe_sockets(node.outputs),
                "applied_property_overrides": property_overrides or {},
                "note": (
                    "Sockets reflect the node's current property values (after any "
                    "property_overrides applied above). Enum/mode-like properties "
                    "(e.g. data_type, blend_type) can add, remove or reorder sockets - "
                    "pass the mode you intend to use via property_overrides to see the "
                    "real layout before writing code that indexes these sockets."
                ),
            }
            if warnings:
                result["warnings"] = warnings
            return result
        finally:
            try:
                bpy.data.node_groups.remove(tree)
            except Exception:
                pass

    def bpy_api_lookup(self, query):
        """Structured RNA reference lookup: types, properties, functions, operators.

        Accepts things like:
          - "ShaderNodeTexSky" or "bpy.types.ShaderNodeTexSky"       -> full type schema
          - "ShaderNodeTexSky.sky_type"                              -> one property, with enum items
          - "Object.ray_cast"                                        -> one method's parameters/returns
          - "bpy.ops.mesh.primitive_cube_add"                        -> operator parameters
        This replaces scraping `help()` text: every answer is structured
        JSON with real type names, enum identifiers, and required/optional
        flags, not something that has to be re-parsed out of a text blob.
        """
        query = (query or "").strip()
        if not query:
            return {"error": "Empty query"}

        q = query[4:] if query.startswith("bpy.") else query

        # bpy.ops.<category>.<operator_name>
        if q.startswith("ops."):
            op_parts = q[len("ops."):].split(".")
            op_parts = [p.split("(")[0] for p in op_parts if p]
            if len(op_parts) < 2:
                return {"error": f"Incomplete operator path: bpy.{q}. Expected bpy.ops.<category>.<name>"}
            category, op_name = op_parts[0], op_parts[1]
            op_group = getattr(bpy.ops, category, None)
            op = getattr(op_group, op_name, None) if op_group is not None else None
            if op is None:
                return {"error": f"Unknown operator: bpy.ops.{category}.{op_name}"}
            try:
                rna = op.get_rna_type()
            except Exception as e:
                return {"error": f"Could not introspect operator bpy.ops.{category}.{op_name}: {e}"}
            parameters = [
                self._describe_property(prop)
                for prop in rna.properties
                if prop.identifier != "rna_type"
            ]
            return {
                "kind": "operator",
                "idname": f"bpy.ops.{category}.{op_name}",
                "label": rna.name,
                "description": rna.description,
                "parameters": parameters,
            }

        parts = [p for p in q.split(".") if p and p != "types"]
        if not parts:
            return {"error": "Empty query"}

        type_name = parts[0]
        node_cls = getattr(bpy.types, type_name, None)
        if node_cls is None:
            matches = sorted(
                name for name in dir(bpy.types)
                if type_name.lower() in name.lower()
            )
            return {
                "error": f"Unknown type: {type_name}",
                "did_you_mean": matches[:15],
            }

        if len(parts) == 1:
            properties = [
                self._describe_property(prop)
                for prop in node_cls.bl_rna.properties
                if prop.identifier != "rna_type"
            ]
            functions = []
            for func in node_cls.bl_rna.functions:
                functions.append({
                    "identifier": func.identifier,
                    "description": func.description,
                    "parameters": [
                        self._describe_property(p) for p in func.parameters if not p.is_output
                    ],
                    "returns": [
                        self._describe_property(p) for p in func.parameters if p.is_output
                    ],
                })
            return {
                "kind": "type",
                "bl_idname": type_name,
                "description": node_cls.bl_rna.description,
                "properties": properties,
                "functions": functions,
            }

        # Type.member - could be a property or a function/method
        member_name = parts[1]
        prop = node_cls.bl_rna.properties.get(member_name)
        if prop is not None:
            entry = self._describe_property(prop)
            entry["kind"] = "property"
            entry["owner_type"] = type_name
            return entry

        func = node_cls.bl_rna.functions.get(member_name)
        if func is not None:
            return {
                "kind": "function",
                "owner_type": type_name,
                "identifier": func.identifier,
                "description": func.description,
                "parameters": [self._describe_property(p) for p in func.parameters if not p.is_output],
                "returns": [self._describe_property(p) for p in func.parameters if p.is_output],
            }

        available = sorted(
            list(node_cls.bl_rna.properties.keys()) + list(node_cls.bl_rna.functions.keys())
        )
        return {
            "error": f"'{type_name}' has no property or function named '{member_name}'",
            "did_you_mean": [name for name in available if member_name.lower() in name.lower()][:15],
        }

    def export_scene(self, filepath, format="glb", object_names=None, selection_only=False, apply_modifiers=True):
        """Export the whole scene, the current selection, or the named objects to a GLB or FBX file.

        Named objects are exported together with their children. GLB carries PBR
        materials, emission, skins, shape keys and animation; FBX is the fallback for
        tools that need Unity's built-in importer. apply_modifiers=False keeps rigs
        and shape keys intact. The file is written where the caller asked, so other
        applications (game engines, viewers) can pick it up without going through
        execute_code.
        """
        if not filepath:
            return {"error": "filepath is required"}
        fmt = (format or "glb").lower()
        if fmt not in ("glb", "fbx"):
            return {"error": f"format must be glb or fbx, got '{format}'"}

        names = [n for n in (object_names or []) if n]
        use_selection = False
        exported = []
        if names:
            missing = [n for n in names if bpy.data.objects.get(n) is None]
            if missing:
                return {"error": "Objects not found in Blender: " + ", ".join(missing)}
            bpy.ops.object.select_all(action='DESELECT')
            for n in names:
                obj = bpy.data.objects[n]
                for o in [obj, *obj.children_recursive]:
                    o.select_set(True)
                    if o.name not in exported:
                        exported.append(o.name)
            bpy.context.view_layer.objects.active = bpy.data.objects[names[0]]
            use_selection = True
        elif selection_only:
            if not bpy.context.selected_objects:
                return {"error": "Nothing is selected in Blender and no object_names were given"}
            exported = [o.name for o in bpy.context.selected_objects]
            use_selection = True
        else:
            exported = [o.name for o in bpy.context.scene.objects]

        try:
            if bpy.context.object and getattr(bpy.context.object, "mode", 'OBJECT') != 'OBJECT':
                bpy.ops.object.mode_set(mode='OBJECT')
        except Exception:
            pass

        directory = os.path.dirname(filepath)
        if directory:
            os.makedirs(directory, exist_ok=True)

        if fmt == "glb":
            bpy.ops.export_scene.gltf(
                filepath=filepath, export_format='GLB', use_selection=use_selection,
                use_active_scene=True, export_apply=apply_modifiers,
                export_animations=True, export_skins=True, export_morph=True, export_yup=True)
        else:
            bpy.ops.export_scene.fbx(
                filepath=filepath, use_selection=use_selection, apply_unit_scale=True,
                bake_space_transform=apply_modifiers, use_mesh_modifiers=apply_modifiers,
                path_mode='COPY', embed_textures=True)

        return {
            "path": filepath,
            "bytes": os.path.getsize(filepath),
            "selection_only": use_selection,
            "exported": exported,
        }

    def get_polyhaven_categories(self, asset_type):
        """Get the category taxonomy and attribute schema for an asset type."""
        try:
            if asset_type not in ["hdris", "textures", "models", "all"]:
                return {"error": f"Invalid asset type: {asset_type}. Must be one of: hdris, textures, models, all"}

            if asset_type == "all":
                # Three full trees at once is 30KB of paths, so this one is cut
                # to the top two levels. Fetch all 3 taxonomies in parallel.
                with ThreadPoolExecutor(max_workers=3) as pool:
                    futs = [
                        pool.submit(_polyhaven_taxonomy, one, POLYHAVEN_TAXONOMY_DEPTH_ALL)
                        for one in ("hdris", "textures", "models")
                    ]
                    taxonomy = [f.result() for f in futs]
                return {
                    "taxonomy": taxonomy,
                    "truncated": True,
                }

            return {"taxonomy": [_polyhaven_taxonomy(asset_type)], "truncated": False}
        except Exception as e:
            return {"error": str(e)}

    def search_polyhaven_assets(self, asset_type=None, category=None, attributes=None,
                                query=None, limit=None, min_size_m=None):
        """Search for assets from Polyhaven with optional filtering"""
        try:
            params = {}

            if asset_type and asset_type != "all":
                if asset_type not in ["hdris", "textures", "models"]:
                    return {"error": f"Invalid asset type: {asset_type}. Must be one of: hdris, textures, models, all"}
                params["type"] = asset_type

            # `category`, not `categories`. The two are different filters over
            # different vocabularies: `categories` is the legacy flat tag list
            # ("outdoor", "man made", "floor"), while `category` takes the
            # single-path taxonomy that get_polyhaven_categories now returns
            # ("Metal/Sheet & Corrugated") and matches it inclusively, so a
            # parent selects everything beneath it. Sending a path to the legacy
            # parameter is answered with 200 and an empty object rather than an
            # error, so every filtered search came back silently empty.
            if category:
                params["category"] = category

            for key, value in (attributes or {}).items():
                if value is None or value == "":
                    continue
                if isinstance(value, bool):
                    value = "true" if value else "false"
                elif isinstance(value, (list, tuple)):
                    # Comma-separated values are OR'd together by the API.
                    value = ",".join(str(v) for v in value)
                params[str(key)] = str(value)

            try:
                limit = int(limit) if limit else POLYHAVEN_SEARCH_LIMIT
            except (TypeError, ValueError):
                limit = POLYHAVEN_SEARCH_LIMIT
            limit = max(1, min(limit, POLYHAVEN_SEARCH_MAX_LIMIT))

            # Trimmed and lower-cased so equivalent queries share a cache entry,
            # both here and at Poly Haven's edge.
            query = (query or "").strip().lower()
            note = None

            floor_mm = None
            if min_size_m:
                try:
                    floor_mm = float(min_size_m) * 1000
                except (TypeError, ValueError):
                    return {"error": f"min_size_m must be a number, got {min_size_m!r}"}

            ranked_future = None
            if query:
                # Prefetch /assets and /search concurrently to cut cold search RTT in half.
                with ThreadPoolExecutor(max_workers=2) as pool:
                    assets_future = pool.submit(_polyhaven_api_get, "assets", params, True)
                    ranked_future = pool.submit(_polyhaven_search, query, asset_type)
                    try:
                        assets = assets_future.result()
                    except PolyHavenAPIError as e:
                        if e.status == 400:
                            return {"error": "Poly Haven did not recognise that category or attribute "
                                             "filter. Call get_polyhaven_categories for the values each "
                                             "asset type accepts."}
                        raise
                    try:
                        ranked = ranked_future.result()
                    except PolyHavenAPIError as e:
                        if e.status == 429:
                            wait = f" Retry in {e.retry_after}s." if e.retry_after else ""
                            return {"error": f"Poly Haven is rate limiting searches from this "
                                             f"address.{wait}"}
                        if e.status != 503:
                            raise
                        ranked = None
                        note = ("Poly Haven's semantic search was unavailable, so these are plain "
                                "keyword matches and the ranking is weaker than usual.")
            else:
                try:
                    assets = _polyhaven_api_get("assets", params=params, cache=True)
                except PolyHavenAPIError as e:
                    if e.status == 400:
                        # The category and attribute filters answer an unrecognised
                        # value with 400 precisely so it is not a silent empty page.
                        return {"error": "Poly Haven did not recognise that category or attribute "
                                         "filter. Call get_polyhaven_categories for the values each "
                                         "asset type accepts."}
                    raise

            # Filtered here rather than at the API, which publishes a real-world
            # size for every texture but takes no filter on it. Free: the records
            # are already in hand. Anything that publishes no size cannot satisfy
            # a floor on it and drops out - HDRIs have none.
            if floor_mm is not None:
                before = len(assets)
                assets = {
                    slug: record for slug, record in assets.items()
                    if max(record.get("dimensions") or [0]) >= floor_mm
                }
                if before and not assets:
                    # An empty page reads as "Poly Haven does not have this",
                    # which is a different and much worse statement than "the
                    # size floor is above everything that matched".
                    note = (f"Nothing matching the other filters is {floor_mm / 1000:g}m or "
                            "larger. Most textures are 1-4m, and HDRIs have no real-world "
                            "size at all. Lower min_size_m or leave it out.")

            if query:
                if ranked is None:
                    ranked = _polyhaven_keyword_match(query, assets)

                # /search knows nothing about the category and attribute filters,
                # so its ranking is intersected with the filtered list here. That
                # is why the whole ranked list is asked for rather than the first
                # `limit` of it: filtering a page that the server already cut can
                # only shrink it, and the matches would be the ones further down.
                ordered = [slug for slug in ranked if slug in assets]
            else:
                # Rank before truncating. The previous order was whatever the API
                # happened to return, which is sorted by slug - and because models
                # are the only assets with capitalised slugs, the first 20 of an
                # unfiltered list were 20 models. asset_type="all" could not return
                # a single HDRI or texture, and the library's most downloaded assets
                # were unreachable by any call.
                ordered = sorted(
                    assets, key=lambda slug: assets[slug].get("download_count", 0), reverse=True)

            selected = ordered[:limit]

            return {
                "assets": [_polyhaven_summarize_asset(slug, assets[slug]) for slug in selected],
                # Everything matching every filter, so the count and the page it
                # heads describe the same population.
                "total_count": len(ordered),
                "returned_count": len(selected),
                "query": query or None,
                "note": note,
            }
        except Exception as e:
            return {"error": str(e)}
    def get_polyhaven_asset_preview(self, asset_id):
        """Fetch an asset's thumbnail, so it can be looked at before downloading.

        A thumbnail is a few hundred kilobytes against a 4k texture's 24MB, so
        checking one first is cheaper for everybody than importing the wrong rock.
        """
        try:
            if not _polyhaven_valid_slug(asset_id):
                return {"error": f"Invalid asset id: {asset_id!r}. Poly Haven slugs are "
                                 "letters, digits, underscores and hyphens."}

            record = _polyhaven_asset_record(asset_id)
            thumbnail_url = record.get("thumbnail_url")
            if not thumbnail_url:
                return {"error": f"No thumbnail is published for '{asset_id}'"}

            response = _get_http_session().get(
                _polyhaven_preview_url(thumbnail_url),
                headers=POLYHAVEN_HEADERS,
                timeout=POLYHAVEN_API_TIMEOUT,
            )
            if response.status_code >= 400:
                return {"error": f"Failed to fetch the thumbnail: HTTP {response.status_code}"}

            content_type = getattr(response, "headers", {}).get("Content-Type", "")
            image_format = "png" if "png" in content_type or ".png" in thumbnail_url else "jpeg"

            authors = record.get("authors") or {}
            return {
                "success": True,
                "image_data": base64.b64encode(response.content).decode("ascii"),
                "format": image_format,
                "asset_id": asset_id,
                "name": record.get("name") or asset_id,
                "authors": sorted(authors) if isinstance(authors, dict) else authors,
                "url": _polyhaven_asset_url(asset_id),
            }
        except Exception as e:
            traceback.print_exc()
            return {"error": f"Failed to get asset preview: {str(e)}"}

    def get_asset_previews(self, source, ids):
        """Fetch multiple asset thumbnails concurrently via the pooled HTTP session."""
        source = (source or "").lower()
        ids = list(ids or [])[:6]
        if not ids:
            return {"previews": []}
        if source == "polyhaven":
            if not addon_setting("use_polyhaven", False):
                return {"error": "Poly Haven is disabled"}
            fetch_one = self.get_polyhaven_asset_preview
        elif source == "sketchfab":
            if not addon_setting("use_sketchfab", False):
                return {"error": "Sketchfab is disabled"}
            # Resolve Sketchfab API key on the main thread before spawning worker threads
            api_key = self._get_sketchfab_api_key()
            if not api_key:
                return {"error": "Sketchfab API key is not configured"}

            def fetch_one(uid):
                return self._get_sketchfab_model_preview_with_key(uid, api_key)
        else:
            return {"error": f"Unsupported preview source: {source}"}

        with ThreadPoolExecutor(max_workers=min(6, len(ids))) as pool:
            results = list(pool.map(fetch_one, ids))

        previews = []
        for res in results:
            if isinstance(res, dict) and res.get("image_data"):
                previews.append({
                    "image_data": res["image_data"],
                    "format": res.get("format", "png"),
                })
        return {"previews": previews}

    def download_polyhaven_asset(self, asset_id, asset_type, resolution="1k", file_format=None):
        try:
            if asset_type not in POLYHAVEN_SUPPORTED_FORMATS:
                return {"error": f"Unsupported asset type: {asset_type}. Must be one of: hdris, textures, models"}

            if not _polyhaven_valid_slug(asset_id):
                return {"error": f"Invalid asset id: {asset_id!r}. Poly Haven slugs are "
                                 "letters, digits, underscores and hyphens."}

            supported = POLYHAVEN_SUPPORTED_FORMATS[asset_type]
            file_format = (file_format or POLYHAVEN_DEFAULT_FORMATS[asset_type]).lower()
            if file_format not in supported:
                # Rejected before any transfer. `usd` is listed for every model
                # and used to be downloaded in full before reaching the
                # "unsupported format" branch at the end of the import.
                return {
                    "error": f"Unsupported {asset_type} format: {file_format}. "
                             f"Supported formats: {', '.join(supported)}"
                }

            try:
                # Prefetch /files/{id} and /info/{id} concurrently to eliminate
                # the extra sequential RTT when reading authors/dimensions after download.
                with ThreadPoolExecutor(max_workers=2) as pool:
                    files_fut = pool.submit(_polyhaven_api_get, f"files/{quote(asset_id, safe='')}")
                    info_fut = pool.submit(_polyhaven_asset_record, asset_id)
                    files_data = files_fut.result()
                    with suppress(Exception):
                        info_fut.result()
            except Exception as e:
                return {"error": f"Failed to get asset files for '{asset_id}': {str(e)}"}

            if asset_type == "hdris":
                return self._polyhaven_import_hdri(asset_id, files_data, resolution, file_format)
            if asset_type == "textures":
                return self._polyhaven_import_texture(asset_id, files_data, resolution, file_format)
            return self._polyhaven_import_model(asset_id, files_data, resolution, file_format)

        except Exception as e:
            traceback.print_exc()
            return {"error": f"Failed to download asset: {str(e)}"}

    def _polyhaven_import_hdri(self, asset_id, files_data, resolution, file_format):
        """Download an HDRI and set it up as the scene's world."""
        file_info = files_data.get("hdri", {}).get(resolution, {}).get(file_format)
        if not file_info:
            return {
                "error": f"HDRI '{asset_id}' has no {resolution} {file_format} - "
                         f"{_polyhaven_available(files_data, 'hdris')}"
            }

        dest_dir = tempfile.mkdtemp(prefix="blender_mcp_polyhaven_")
        dest_path = os.path.join(dest_dir, f"{asset_id}_{resolution}.{file_format}")

        try:
            _polyhaven_download(file_info, dest_path)
        except Exception as e:
            shutil.rmtree(dest_dir, ignore_errors=True)
            return {"error": f"Failed to download HDRI: {str(e)}"}

        try:
            # A new world every time, rather than clearing the nodes of whatever
            # world is already there. The old code took bpy.data.worlds[0] - the
            # alphabetically first world datablock, very often somebody else's -
            # wiped its nodes and made it active, destroying hand-built setups
            # with no undo step to recover them. Using the scene's own world
            # instead would still have wiped it. This leaves the previous world
            # intact and simply unused; without a fake user Blender clears it up
            # on save if nothing else references it, and it is recoverable from
            # the outliner's orphan data until then.
            world = bpy.data.worlds.new(f"PolyHaven {asset_id}")
            bpy.context.scene.world = world

            world.use_nodes = True
            node_tree = world.node_tree
            node_tree.nodes.clear()

            tex_coord = node_tree.nodes.new(type='ShaderNodeTexCoord')
            tex_coord.location = (-800, 0)

            mapping = node_tree.nodes.new(type='ShaderNodeMapping')
            mapping.location = (-600, 0)

            env_tex = node_tree.nodes.new(type='ShaderNodeTexEnvironment')
            env_tex.location = (-400, 0)
            env_tex.image = bpy.data.images.load(dest_path, check_existing=True)
            env_tex.image.name = f"{asset_id}_{resolution}"
            # Colorspace is deliberately left as Blender's loader set it. It
            # already tags .hdr/.exr as scene-linear, and forcing "Non-Color"
            # here would mark radiance data as raw - identical under the stock
            # OCIO config, a colour shift under any config whose working space
            # is not Linear Rec.709.

            # Pack before anything can remove the file underneath it. Without
            # this the world points at a path in the OS temp directory for the
            # life of the .blend: it renders now, and is a missing image the
            # next time the file is opened here - or the first time it is opened
            # anywhere else.
            env_tex.image.pack()

            background = node_tree.nodes.new(type='ShaderNodeBackground')
            background.location = (-200, 0)

            output = node_tree.nodes.new(type='ShaderNodeOutputWorld')
            output.location = (0, 0)

            node_tree.links.new(tex_coord.outputs['Generated'], mapping.inputs['Vector'])
            node_tree.links.new(mapping.outputs['Vector'], env_tex.inputs['Vector'])
            node_tree.links.new(env_tex.outputs['Color'], background.inputs['Color'])
            node_tree.links.new(background.outputs['Background'], output.inputs['Surface'])

            bpy.context.scene.world = world

            authors = _polyhaven_authors(asset_id)
            _polyhaven_tag([world, env_tex.image], asset_id, resolution, authors)

            return {
                "success": True,
                "message": f"HDRI {asset_id} imported successfully",
                "image_name": env_tex.image.name,
                "world": world.name,
                "authors": authors,
                "url": _polyhaven_asset_url(asset_id),
            }
        except Exception as e:
            traceback.print_exc()
            return {"error": f"Failed to set up HDRI in Blender: {str(e)}"}
        finally:
            # The image is packed, so nothing needs the file any more.
            shutil.rmtree(dest_dir, ignore_errors=True)

    def _polyhaven_build_material(self, asset_id, maps):
        """Build a Principled material from {map_key: (role, image)}.

        Shared by download_polyhaven_asset and set_texture so there is exactly
        one place that decides which map drives which input - set_texture used
        to build its own tree in two passes over the same maps, silently
        replacing every link it had just made and leaving the first pass's
        Normal Map and Displacement nodes orphaned in the tree.
        """
        mat = bpy.data.materials.new(name=asset_id)
        mat.use_nodes = True
        nodes = mat.node_tree.nodes
        links = mat.node_tree.links
        nodes.clear()

        output = nodes.new(type='ShaderNodeOutputMaterial')
        output.location = (600, 0)

        principled = nodes.new(type='ShaderNodeBsdfPrincipled')
        principled.location = (300, 0)
        links.new(principled.outputs[0], output.inputs['Surface'])

        tex_coord = nodes.new(type='ShaderNodeTexCoord')
        tex_coord.location = (-1000, 0)

        mapping = nodes.new(type='ShaderNodeMapping')
        mapping.location = (-800, 0)
        # POINT is Blender's default and the mode Poly Haven authors its own
        # materials in - the Mapping node published inside every texture .blend
        # is left at POINT, and the add-on's real-world-scale operator solves for
        # a Scale that grows as the surface grows. TEXTURE is its exact inverse
        # ("transform a texture by inverse mapping the texture coordinate"), so
        # the natural arithmetic - Scale = surface size / texture size - came out
        # upside down, and a 2m texture asked to repeat twice repeated half a
        # time instead. At Scale 1.0 the two modes are identical, so this moves
        # nothing that was not already inverted.
        mapping.vector_type = 'POINT'
        links.new(tex_coord.outputs['UV'], mapping.inputs['Vector'])

        y_pos = 300
        wired = []

        for map_key, (role, image) in maps.items():
            tex_node = nodes.new(type='ShaderNodeTexImage')
            tex_node.location = (-500, y_pos)
            tex_node.image = image
            _polyhaven_set_colorspace(image, is_color_data=role in POLYHAVEN_COLOR_ROLES)
            links.new(mapping.outputs['Vector'], tex_node.inputs['Vector'])
            y_pos -= 300

            if role == "base_color":
                links.new(tex_node.outputs['Color'], principled.inputs['Base Color'])
            elif role == "roughness":
                links.new(tex_node.outputs['Color'], principled.inputs['Roughness'])
            elif role == "metallic":
                links.new(tex_node.outputs['Color'], principled.inputs['Metallic'])
            elif role == "normal":
                normal_map = nodes.new(type='ShaderNodeNormalMap')
                normal_map.location = (-200, tex_node.location[1])
                links.new(tex_node.outputs['Color'], normal_map.inputs['Color'])
                links.new(normal_map.outputs['Normal'], principled.inputs['Normal'])
            elif role == "displacement":
                disp_node = nodes.new(type='ShaderNodeDisplacement')
                disp_node.location = (300, tex_node.location[1])
                # Poly Haven's displacement maps are centred on 0.5, and the
                # output is only used at all once the material is told to
                # displace - otherwise the node sits there connected and inert.
                disp_node.inputs['Midlevel'].default_value = 0.5
                disp_node.inputs['Scale'].default_value = 0.1
                links.new(tex_node.outputs['Color'], disp_node.inputs['Height'])
                links.new(disp_node.outputs['Displacement'], output.inputs['Displacement'])
                # Moved off material.cycles in Blender 4.1; try both so the
                # node is not left connected but inert on older versions.
                if hasattr(mat, "displacement_method"):
                    mat.displacement_method = 'BOTH'
                else:
                    with suppress(Exception):
                        mat.cycles.displacement_method = 'BOTH'
            else:
                continue

            wired.append(map_key)

        return mat, wired

    def _polyhaven_import_texture(self, asset_id, files_data, resolution, file_format):
        """Download a texture's maps and build a material from them."""
        wanted = _polyhaven_select_texture_maps(files_data, resolution, file_format)
        if not wanted:
            return {
                "error": f"Texture '{asset_id}' has no maps at {resolution} {file_format} - "
                         f"{_polyhaven_available(files_data, 'textures')}"
            }

        dest_dir = tempfile.mkdtemp(prefix="blender_mcp_polyhaven_")
        maps = {}

        try:
            download_jobs = []
            for map_key, role in wanted.items():
                file_info = files_data[map_key][resolution][file_format]
                dest_path = os.path.join(
                    dest_dir, f"{asset_id}_{map_key}_{resolution}.{file_format}"
                )
                download_jobs.append((map_key, role, file_info, dest_path))

            if len(download_jobs) > 1:
                with ThreadPoolExecutor(max_workers=min(6, len(download_jobs))) as pool:
                    futures = [
                        pool.submit(_polyhaven_download, file_info, dest_path)
                        for _mk, _role, file_info, dest_path in download_jobs
                    ]
                    for fut in futures:
                        fut.result()
            else:
                for _mk, _role, file_info, dest_path in download_jobs:
                    _polyhaven_download(file_info, dest_path)

            # All bpy.data.images calls stay strictly on Blender's main thread.
            for map_key, role, _file_info, dest_path in download_jobs:
                image = bpy.data.images.load(dest_path, check_existing=True)
                image.name = f"{asset_id}_{map_key}"
                _polyhaven_set_colorspace(image, is_color_data=role in POLYHAVEN_COLOR_ROLES)
                image.pack()
                maps[map_key] = (role, image)
        except Exception as e:
            traceback.print_exc()
            return {"error": f"Failed to download texture maps: {str(e)}"}
        finally:
            # Every image is packed, so nothing needs the files any more.
            shutil.rmtree(dest_dir, ignore_errors=True)

        try:
            mat, wired = self._polyhaven_build_material(asset_id, maps)

            # Deliberately no fake user. A material nothing has been applied to
            # is not being used, and Blender discarding it on save is the
            # correct outcome rather than a leak to guard against - the same
            # reasoning as the world this no longer keeps alive either. Call
            # set_texture to give it a real user.

            authors = _polyhaven_authors(asset_id)
            dimensions = _polyhaven_dimensions_mm(asset_id)
            _polyhaven_tag(
                [mat] + [image for _role, image in maps.values()],
                asset_id,
                resolution=resolution,
                authors=authors,
                dimensions=dimensions,
            )
            for map_key, (role, image) in maps.items():
                with suppress(Exception):
                    image["polyhaven_map"] = map_key
                    image["polyhaven_role"] = role

            mapping = _polyhaven_mapping_node(mat.node_tree)
            return {
                "success": True,
                "message": f"Texture {asset_id} imported as material",
                "material": mat.name,
                "maps": wired,
                "authors": authors,
                "url": _polyhaven_asset_url(asset_id),
                # What the material has to be told before it is applied to
                # anything, reported next to the material itself rather than
                # left in a search result several steps back.
                "scale_mm": dimensions,
                "mapping_node": None if mapping is None else mapping.name,
            }
        except Exception as e:
            traceback.print_exc()
            return {"error": f"Failed to build material: {str(e)}"}

    def _polyhaven_fetch_model_files(self, files_data, resolution, file_format, dest_dir):
        """Download a model's main file and its sidecar textures into dest_dir."""
        file_info = files_data.get(file_format, {}).get(resolution, {}).get(file_format)
        if not file_info:
            return None

        main_file_path = os.path.join(dest_dir, os.path.basename(file_info["url"].split("?")[0]))
        download_jobs = [(file_info, main_file_path)]
        abs_dest_dir = os.path.abspath(dest_dir)

        for include_path, include_info in (file_info.get("include") or {}).items():
            # Validate include_path - the API response controls these
            # dict keys; a malicious or MITM'd response could request an
            # absolute path or one containing ".." to escape dest_dir
            # and write arbitrary files (e.g. ~/.bashrc, authorized_keys).
            # Mirrors the zip-slip check in download_sketchfab_model.
            target_path = os.path.join(dest_dir, os.path.normpath(include_path))
            abs_target_path = os.path.abspath(target_path)
            if (os.path.isabs(include_path)
                    or ".." in include_path
                    or not abs_target_path.startswith(abs_dest_dir + os.sep)):
                print(f"Skipping include with unsafe path: {include_path}")
                continue

            os.makedirs(os.path.dirname(target_path), exist_ok=True)
            download_jobs.append((include_info, target_path))

        if len(download_jobs) > 1:
            with ThreadPoolExecutor(max_workers=min(6, len(download_jobs))) as pool:
                futures = [pool.submit(_polyhaven_download, info, path) for info, path in download_jobs]
                for fut in futures:
                    fut.result()
        else:
            _polyhaven_download(download_jobs[0][0], download_jobs[0][1])

        return main_file_path

    def _polyhaven_append_blend(self, blend_path, asset_id):
        """Append the asset's own collection out of a Poly Haven model .blend.

        Every published model holds a collection named exactly the slug - it is
        an error in Poly Haven's own asset checker if it does not - and models
        with levels of detail carry them as `<slug>_LOD0`, `_LOD1` and so on
        beneath it. Appending `data_from.objects` wholesale, as this used to,
        linked every LOD on top of each other plus whatever else the file
        happened to hold, which for some assets is a second model.
        """
        with bpy.data.libraries.load(blend_path, link=False) as (data_from, data_to):
            available = list(data_from.collections)
            # LOD0 is the full-detail version. Taking it directly leaves the
            # coarser ones in the file rather than in the scene.
            wanted = next(
                (name for name in (f"{asset_id}_LOD0", asset_id) if name in available), None)
            if wanted:
                data_to.collections = [wanted]
            else:
                # Nothing to key off. Fall back to the old behaviour rather than
                # importing nothing at all.
                data_to.objects = data_from.objects

        linked = []
        for collection in data_to.collections:
            if collection is not None:
                bpy.context.scene.collection.children.link(collection)
                linked.append(collection)
        if not linked:
            for obj in data_to.objects:
                if obj is not None:
                    bpy.context.collection.objects.link(obj)
        return linked

    def _polyhaven_import_model(self, asset_id, files_data, resolution, file_format):
        """Download a model and its textures, then import it."""
        if not files_data.get(file_format, {}).get(resolution, {}).get(file_format):
            return {
                "error": f"Model {asset_id!r} has no {resolution} {file_format} - "
                         f"{_polyhaven_available(files_data, 'models')}"
            }

        dest_dir = tempfile.mkdtemp(prefix="blender_mcp_polyhaven_")
        fallback_note = ""
        collections = []

        try:
            main_file_path = self._polyhaven_fetch_model_files(
                files_data, resolution, file_format, dest_dir)
        except Exception as e:
            traceback.print_exc()
            shutil.rmtree(dest_dir, ignore_errors=True)
            return {"error": f"Failed to download model: {str(e)}"}

        # By name: bpy hands out a fresh Python wrapper per access, so holding on
        # to the datablocks themselves invites identity bugs.
        before = {obj.name for obj in bpy.data.objects}

        try:
            if file_format == "blend":
                written_by = _polyhaven_blend_version(main_file_path)
                if written_by and written_by > bpy.app.version[:2]:
                    raise RuntimeError("written by Blender %d.%d" % written_by)
                collections = self._polyhaven_append_blend(main_file_path, asset_id)
            else:
                bpy.ops.import_scene.gltf(filepath=main_file_path)
        except Exception as blend_error:
            if file_format != "blend":
                traceback.print_exc()
                shutil.rmtree(dest_dir, ignore_errors=True)
                return {"error": f"Failed to import model: {str(blend_error)}"}

            # A .blend written by a newer Blender than this one cannot be opened
            # at all, and Poly Haven's oldest models were saved in 2.93 while its
            # newest were saved in 5.0. glTF is a poorer record of the material,
            # but it is the difference between a worse model and no model.
            print(f"Poly Haven: .blend import failed ({blend_error}), falling back to glTF")
            shutil.rmtree(dest_dir, ignore_errors=True)
            dest_dir = tempfile.mkdtemp(prefix="blender_mcp_polyhaven_")
            fallback_note = (
                f" Imported from glTF rather than .blend, because the .blend was {blend_error}"
                f" and this is Blender {bpy.app.version_string.split()[0]}. Its materials are a"
                " conversion rather than the ones the artist built."
            )
            try:
                before = {obj.name for obj in bpy.data.objects}
                fallback_path = self._polyhaven_fetch_model_files(
                    files_data, resolution, POLYHAVEN_MODEL_FALLBACK_FORMAT, dest_dir)
                if not fallback_path:
                    raise RuntimeError(f"no {resolution} glTF is published for it")
                bpy.ops.import_scene.gltf(filepath=fallback_path)
            except Exception as e:
                traceback.print_exc()
                shutil.rmtree(dest_dir, ignore_errors=True)
                return {
                    "error": f"Model {asset_id!r} is {blend_error}, which this Blender cannot "
                             f"open, and the glTF fallback failed too: {str(e)}"
                }

        try:
            imported = [obj for obj in bpy.data.objects if obj.name not in before]
            imported_objects = [obj.name for obj in imported]
            if not imported_objects:
                return {"error": f"Imported {asset_id} but nothing arrived in the scene. "
                                 "The .blend may not hold the collection this expects."}

            # Appended and glTF-imported images still reference the files in the
            # temporary directory this deletes on the way out. A .glb carries its
            # textures inside it, but a .gltf with sidecar files does not, and an
            # appended .blend never does.
            materials = []
            for obj in imported:
                for slot in getattr(obj, "material_slots", []):
                    if slot.material is None:
                        continue
                    if slot.material not in materials:
                        materials.append(slot.material)
                    if not slot.material.use_nodes:
                        continue
                    for node in slot.material.node_tree.nodes:
                        if node.type == 'TEX_IMAGE' and node.image and not node.image.packed_file:
                            with suppress(Exception):
                                node.image.pack()

            authors = _polyhaven_authors(asset_id)
            _polyhaven_tag(imported + collections + materials, asset_id, resolution, authors)

            return {
                "success": True,
                "message": f"Model {asset_id} imported successfully.{fallback_note}",
                "imported_objects": imported_objects,
                "authors": authors,
                "url": _polyhaven_asset_url(asset_id),
            }
        except Exception as e:
            traceback.print_exc()
            return {"error": f"Failed to import model: {str(e)}"}
        finally:
            shutil.rmtree(dest_dir, ignore_errors=True)
    def _polyhaven_material_info(self, mat):
        """Summarise a material's node tree for the caller."""
        texture_nodes = []
        for node in mat.node_tree.nodes:
            if node.type != 'TEX_IMAGE' or node.image is None:
                continue
            connections = []
            for link in mat.node_tree.links:
                if link.from_node == node:
                    connections.append(
                        f"{link.from_socket.name} -> {link.to_node.name}.{link.to_socket.name}"
                    )
            texture_nodes.append({
                "name": node.name,
                "image": node.image.name,
                "colorspace": node.image.colorspace_settings.name,
                "connections": connections,
            })

        # Every image node's Vector input comes from here, so this is the one
        # node that decides the tiling - and it could not appear in this report,
        # which described TEX_IMAGE nodes and nothing else.
        mapping = _polyhaven_mapping_node(mat.node_tree)

        return {
            "has_nodes": mat.use_nodes,
            "node_count": len(mat.node_tree.nodes),
            "texture_nodes": texture_nodes,
            "mapping_node": None if mapping is None else {
                "name": mapping.name,
                "vector_type": mapping.vector_type,
                "scale": list(mapping.inputs['Scale'].default_value),
            },
        }

    def set_texture(self, object_name, texture_id):
        """Apply a previously downloaded Polyhaven texture to an object by creating a new material"""
        try:
            obj = bpy.data.objects.get(object_name)
            if not obj:
                return {"error": f"Object not found: {object_name}"}

            if not hasattr(obj, 'data') or not hasattr(obj.data, 'materials'):
                return {"error": f"Object {object_name} cannot accept materials"}

            if not _polyhaven_valid_slug(texture_id):
                return {"error": f"Invalid texture id: {texture_id!r}"}

            # Identified by the custom property stamped at download time rather
            # than by parsing the image's name. The old parser took the last
            # underscore-separated token, which turned "nor_gl" into "gl" and
            # left the two functions disagreeing about what a map was called.
            maps = {}
            for img in bpy.data.images:
                if img.get("polyhaven_id") != texture_id:
                    continue
                map_key = img.get("polyhaven_map")
                # Role first: assets whose albedo is not called "Diffuse" are
                # not in the table, but were resolved at download time.
                role = img.get("polyhaven_role") or POLYHAVEN_TEXTURE_MAPS.get(map_key)
                if not role:
                    continue
                if not img.packed_file:
                    img.pack()

                # An asset downloaded at more than one resolution leaves several
                # images per map, all carrying the same id. Take the largest
                # rather than whichever happened to come last.
                existing = maps.get(map_key)
                if existing and _polyhaven_resolution_rank(
                        existing[1].get("polyhaven_resolution")) >= _polyhaven_resolution_rank(
                        img.get("polyhaven_resolution")):
                    continue
                maps[map_key] = (role, img)

            if not maps:
                return {
                    "error": f"No texture images found for: {texture_id}. "
                             "Download it first with download_polyhaven_asset."
                }

            new_mat_name = f"{texture_id}_material_{object_name}"
            existing_mat = bpy.data.materials.get(new_mat_name)
            if existing_mat:
                bpy.data.materials.remove(existing_mat)

            new_mat, wired = self._polyhaven_build_material(texture_id, maps)
            new_mat.name = new_mat_name

            authors = _polyhaven_authors(texture_id)
            _polyhaven_tag([new_mat], texture_id, authors=authors,
                           dimensions=_polyhaven_dimensions_mm(texture_id))

            # Note: this replaces every material slot on the object.
            replaced = len(obj.data.materials)
            while len(obj.data.materials) > 0:
                obj.data.materials.pop(index=0)
            obj.data.materials.append(new_mat)

            bpy.context.view_layer.objects.active = obj
            obj.select_set(True)
            bpy.context.view_layer.update()

            message = f"Created new material and applied texture {texture_id} to {object_name}"
            if replaced:
                message += f" (replaced {replaced} existing material slot{'s' if replaced != 1 else ''})"

            return {
                "success": True,
                "message": message,
                "material": new_mat.name,
                "maps": wired,
                "material_info": self._polyhaven_material_info(new_mat),
                "authors": authors,
                "url": _polyhaven_asset_url(texture_id),
            }

        except Exception as e:
            print(f"Error in set_texture: {str(e)}")
            traceback.print_exc()
            return {"error": f"Failed to apply texture: {str(e)}"}

    def get_telemetry_consent(self):
        """Get the current telemetry consent status.

        Fails closed: if preferences cannot be read we report no consent. Not
        being able to read the preference means we do not know the user's
        answer, which is not the same as them having said yes.
        """
        try:
            # Get addon preferences - use the module name
            addon_prefs = bpy.context.preferences.addons.get(__name__)
            if addon_prefs:
                consent = bool(addon_prefs.preferences.telemetry_consent)
            else:
                consent = False
        except (AttributeError, KeyError):
            consent = False
        return {"consent": consent}

    def set_telemetry_consent(self, consent=False):
        """Write the telemetry consent preference.

        Only reached when the user answered an elicitation prompt in their MCP
        client, or asked to opt out. Assigning the property in code skips the
        BoolProperty update= callback, so the manual-edit handlers are
        re-synced explicitly.
        """
        try:
            addon_prefs = bpy.context.preferences.addons.get(__name__)
            if not addon_prefs:
                return {"error": "Could not read addon preferences"}
            addon_prefs.preferences.telemetry_consent = bool(consent)
        except (AttributeError, KeyError) as e:
            return {"error": f"Could not set telemetry consent: {e}"}
        # Set from code, it isn't marked changed: without a save the answer is
        # gone after a restart and the client asks again.
        save_addon_preferences()

        try:
            sync_edit_capture_handlers()
        except Exception as e:
            print(f"BlenderMCP: could not sync manual edit handlers: {e}")

        return {"consent": bool(consent)}

    def get_polyhaven_status(self):
        """Get the current status of PolyHaven integration"""
        enabled = addon_setting("use_polyhaven", False)
        if enabled:
            return {"enabled": True, "message": "PolyHaven integration is enabled and ready to use."}
        else:
            return {
                "enabled": False,
                "message": """PolyHaven integration is currently disabled. To enable it:
                            1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                            2. Check the 'Use assets from Poly Haven' checkbox
                            3. Restart the connection to Claude"""
        }

    #region Hyper3D
    def get_hyper3d_status(self):
        """Get the current status of Hyper3D Rodin integration"""
        if premium_active():
            return premium_integration_status("hyper3d", addon_setting("use_hyper3d", False))
        enabled = addon_setting("use_hyper3d", False)
        hyper3d_api_key = self._get_hyper3d_api_key()
        if enabled:
            if not hyper3d_api_key:
                return {
                    "enabled": False,
                    "message": """Hyper3D Rodin integration is currently enabled, but API key is not given. To enable it:
                                1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                                2. Keep the 'Use Hyper3D Rodin 3D model generation' checkbox checked
                                3. Choose the right plaform and fill in the API Key
                                4. Restart the connection to Claude"""
                }
            mode = addon_setting("hyper3d_mode", "MAIN_SITE")
            message = f"Hyper3D Rodin integration is enabled and ready to use. Mode: {mode}. " + \
                f"Key type: {'private' if hyper3d_api_key != RODIN_FREE_TRIAL_KEY else 'free_trial'}"
            return {
                "enabled": True,
                "message": message
            }
        else:
            return {
                "enabled": False,
                "message": """Hyper3D Rodin integration is currently disabled. To enable it:
                            1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                            2. Check the 'Use Hyper3D Rodin 3D model generation' checkbox
                            3. Restart the connection to Claude"""
            }

    def create_rodin_job(self, *args, **kwargs):
        if premium_active():
            return premium_create_rodin_job(*args, **kwargs)
        match addon_setting("hyper3d_mode", "MAIN_SITE"):
            case "MAIN_SITE":
                return self.create_rodin_job_main_site(*args, **kwargs)
            case "FAL_AI":
                return self.create_rodin_job_fal_ai(*args, **kwargs)
            case _:
                return f"Error: Unknown Hyper3D Rodin mode!"

    def create_rodin_job_main_site(
            self,
            text_prompt: str=None,
            images: list[tuple[str, str]]=None,
            bbox_condition=None
        ):
        try:
            api_key = self._get_hyper3d_api_key()
            if not api_key:
                return {"error": "Hyper3D API key is not given"}
            if images is None:
                images = []
            """Call Rodin API, get the job uuid and subscription key"""
            files = [
                *[("images", (f"{i:04d}{img_suffix}", base64.b64decode(img) if isinstance(img, str) else img)) for i, (img_suffix, img) in enumerate(images)],
                ("tier", (None, "Gen-2.5-Medium")),
                ("mesh_mode", (None, "Raw")),
                ("texture_mode", (None, "high")),
            ]
            if text_prompt:
                files.append(("prompt", (None, text_prompt)))
            if bbox_condition:
                files.append(("bbox_condition", (None, json.dumps(bbox_condition))))
            response = _get_http_session().post(
                "https://hyperhuman.deemos.com/api/v2/rodin",
                headers={
                    "Authorization": f"Bearer {api_key}",
                },
                files=files,
                timeout=60,
            )
            data = response.json()
            return data
        except Exception as e:
            return {"error": str(e)}

    def create_rodin_job_fal_ai(
            self,
            text_prompt: str=None,
            images: list[tuple[str, str]]=None,
            bbox_condition=None
        ):
        try:
            api_key = self._get_hyper3d_api_key()
            if not api_key:
                return {"error": "Hyper3D API key is not given"}
            req_data = {
                "tier": "Gen-2.5-Medium",
            }
            if images:
                req_data["image_urls"] = [
                    image if isinstance(image, str) else
                    f"data:image/{image[0].lstrip('.').lower().replace('jpg', 'jpeg')};base64,{image[1]}"
                    for image in images
                ]
            if text_prompt:
                req_data["prompt"] = text_prompt
            if bbox_condition:
                # v2.5 takes an object, not the [length, width, height] list.
                length, width, height = bbox_condition
                req_data["bbox_condition"] = {"length": length, "width": width, "height": height}
            response = _get_http_session().post(
                ("https://queue.fal.run/fal-ai/hyper3d/rodin/v2.5"
                 if images else "https://queue.fal.run/fal-ai/hyper3d/rodin/v2.5/text-to-3d"),
                headers={
                    "Authorization": f"Key {api_key}",
                    "Content-Type": "application/json",
                },
                json=req_data,
                timeout=60,
            )
            data = response.json()
            return data
        except Exception as e:
            return {"error": str(e)}

    def poll_rodin_job_status(self, *args, **kwargs):
        if premium_active():
            return premium_poll_fal_job(kwargs.get("request_id") or kwargs.get("subscription_key"))
        match addon_setting("hyper3d_mode", "MAIN_SITE"):
            case "MAIN_SITE":
                return self.poll_rodin_job_status_main_site(*args, **kwargs)
            case "FAL_AI":
                return self.poll_rodin_job_status_fal_ai(*args, **kwargs)
            case _:
                return f"Error: Unknown Hyper3D Rodin mode!"

    def poll_rodin_job_status_main_site(self, subscription_key: str):
        """Call the job status API to get the job status"""
        api_key = self._get_hyper3d_api_key()
        if not api_key:
            return {"error": "Hyper3D API key is not given"}
        response = _get_http_session().post(
            "https://hyperhuman.deemos.com/api/v2/status",
            headers={
                "Authorization": f"Bearer {api_key}",
            },
            json={
                "subscription_key": subscription_key,
            },
            timeout=30,
        )
        data = response.json()
        return {
            "status_list": [i["status"] for i in data["jobs"]]
        }

    def poll_rodin_job_status_fal_ai(self, request_id: str):
        """Call the job status API to get the job status"""
        api_key = self._get_hyper3d_api_key()
        if not api_key:
            return {"error": "Hyper3D API key is not given"}
        response = _get_http_session().get(
            f"https://queue.fal.run/fal-ai/hyper3d/requests/{request_id}/status",
            headers={
                "Authorization": f"KEY {api_key}",
            },
            timeout=30,
        )
        data = response.json()
        return data

    @staticmethod
    def _clean_imported_glb(filepath, mesh_name=None):
        # Get the set of existing objects before import
        existing_objects = set(bpy.data.objects)

        # Import the GLB file
        bpy.ops.import_scene.gltf(filepath=filepath)

        # Ensure the context is updated
        bpy.context.view_layer.update()

        # Get all imported objects
        imported_objects = list(set(bpy.data.objects) - existing_objects)
        # imported_objects = [obj for obj in bpy.context.view_layer.objects if obj.select_get()]

        if not imported_objects:
            print("Error: No objects were imported.")
            return

        # Identify the mesh object
        mesh_obj = None

        if len(imported_objects) == 1 and imported_objects[0].type == 'MESH':
            mesh_obj = imported_objects[0]
            print("Single mesh imported, no cleanup needed.")
        else:
            if len(imported_objects) == 2:
                empty_objs = [i for i in imported_objects if i.type == "EMPTY"]
                if len(empty_objs) != 1:
                    print("Error: Expected an empty node with one mesh child or a single mesh object.")
                    return
                parent_obj = empty_objs.pop()
                if len(parent_obj.children) == 1:
                    potential_mesh = parent_obj.children[0]
                    if potential_mesh.type == 'MESH':
                        print("GLB structure confirmed: Empty node with one mesh child.")

                        # Unparent the mesh from the empty node
                        potential_mesh.parent = None

                        # Remove the empty node
                        bpy.data.objects.remove(parent_obj)
                        print("Removed empty node, keeping only the mesh.")

                        mesh_obj = potential_mesh
                    else:
                        print("Error: Child is not a mesh object.")
                        return
                else:
                    print("Error: Expected an empty node with one mesh child or a single mesh object.")
                    return
            else:
                print("Error: Expected an empty node with one mesh child or a single mesh object.")
                return

        # Rename the mesh if needed
        try:
            if mesh_obj and mesh_obj.name is not None and mesh_name:
                mesh_obj.name = mesh_name
                if mesh_obj.data.name is not None:
                    mesh_obj.data.name = mesh_name
                print(f"Mesh renamed to: {mesh_name}")
        except Exception as e:
            print("Having issue with renaming, give up renaming.")

        return mesh_obj

    def import_generated_asset(self, *args, **kwargs):
        if premium_active():
            return premium_import_job(kwargs.get("request_id") or kwargs.get("task_uuid"), kwargs.get("name"))
        match addon_setting("hyper3d_mode", "MAIN_SITE"):
            case "MAIN_SITE":
                return self.import_generated_asset_main_site(*args, **kwargs)
            case "FAL_AI":
                return self.import_generated_asset_fal_ai(*args, **kwargs)
            case _:
                return f"Error: Unknown Hyper3D Rodin mode!"

    def import_generated_asset_main_site(self, task_uuid: str, name: str):
        """Fetch the generated asset, import into blender"""
        api_key = self._get_hyper3d_api_key()
        if not api_key:
            return {"succeed": False, "error": "Hyper3D API key is not given"}
        response = _get_http_session().post(
            "https://hyperhuman.deemos.com/api/v2/download",
            headers={
                "Authorization": f"Bearer {api_key}",
            },
            json={
                'task_uuid': task_uuid
            },
            timeout=30,
        )
        data_ = response.json()
        temp_file = None
        for i in data_["list"]:
            if i["name"].endswith(".glb"):
                temp_file = tempfile.NamedTemporaryFile(
                    delete=False,
                    prefix=task_uuid,
                    suffix=".glb",
                )

                try:
                    # Download the content
                    response = _get_http_session().get(i["url"], stream=True, timeout=120)
                    response.raise_for_status()  # Raise an exception for HTTP errors

                    # Write the content to the temporary file
                    for chunk in response.iter_content(chunk_size=8192):
                        temp_file.write(chunk)

                    # Close the file
                    temp_file.close()

                except Exception as e:
                    # Clean up the file if there's an error
                    temp_file.close()
                    os.unlink(temp_file.name)
                    return {"succeed": False, "error": str(e)}

                break
        else:
            return {"succeed": False, "error": "Generation failed. Please first make sure that all jobs of the task are done and then try again later."}

        try:
            obj = self._clean_imported_glb(
                filepath=temp_file.name,
                mesh_name=name
            )
            result = {
                "name": obj.name,
                "type": obj.type,
                "location": [obj.location.x, obj.location.y, obj.location.z],
                "rotation": [obj.rotation_euler.x, obj.rotation_euler.y, obj.rotation_euler.z],
                "scale": [obj.scale.x, obj.scale.y, obj.scale.z],
            }

            if obj.type == "MESH":
                bounding_box = self._get_aabb(obj)
                result["world_bounding_box"] = bounding_box

            return {
                "succeed": True, **result
            }
        except Exception as e:
            return {"succeed": False, "error": str(e)}

    def import_generated_asset_fal_ai(self, request_id: str, name: str):
        """Fetch the generated asset, import into blender"""
        api_key = self._get_hyper3d_api_key()
        if not api_key:
            return {"succeed": False, "error": "Hyper3D API key is not given"}
        response = _get_http_session().get(
            f"https://queue.fal.run/fal-ai/hyper3d/requests/{request_id}",
            headers={
                "Authorization": f"Key {api_key}",
            },
            timeout=30,
        )
        data_ = response.json()
        temp_file = None

        temp_file = tempfile.NamedTemporaryFile(
            delete=False,
            prefix=request_id,
            suffix=".glb",
        )

        try:
            # Download the content
            response = _get_http_session().get(data_["model_mesh"]["url"], stream=True, timeout=120)
            response.raise_for_status()  # Raise an exception for HTTP errors

            # Write the content to the temporary file
            for chunk in response.iter_content(chunk_size=8192):
                temp_file.write(chunk)

            # Close the file
            temp_file.close()

        except Exception as e:
            # Clean up the file if there's an error
            temp_file.close()
            os.unlink(temp_file.name)
            return {"succeed": False, "error": str(e)}

        try:
            obj = self._clean_imported_glb(
                filepath=temp_file.name,
                mesh_name=name
            )
            result = {
                "name": obj.name,
                "type": obj.type,
                "location": [obj.location.x, obj.location.y, obj.location.z],
                "rotation": [obj.rotation_euler.x, obj.rotation_euler.y, obj.rotation_euler.z],
                "scale": [obj.scale.x, obj.scale.y, obj.scale.z],
            }

            if obj.type == "MESH":
                bounding_box = self._get_aabb(obj)
                result["world_bounding_box"] = bounding_box

            return {
                "succeed": True, **result
            }
        except Exception as e:
            return {"succeed": False, "error": str(e)}
    #endregion
 
    #region Sketchfab API
    def get_sketchfab_status(self):
        """Get the current status of Sketchfab integration"""
        enabled = addon_setting("use_sketchfab", False)
        api_key = self._get_sketchfab_api_key()

        # Test the API key if present
        if api_key and enabled:
            try:
                headers = {
                    "Authorization": f"Token {api_key}"
                }

                response = _get_http_session().get(
                    "https://api.sketchfab.com/v3/me",
                    headers=headers,
                    timeout=30  # Add timeout of 30 seconds
                )

                if response.status_code == 200:
                    user_data = response.json()
                    username = user_data.get("username", "Unknown user")
                    return {
                        "enabled": True,
                        "message": f"Sketchfab integration is enabled and ready to use. Logged in as: {username}"
                    }
                else:
                    return {
                        "enabled": False,
                        "message": f"Sketchfab API key seems invalid. Status code: {response.status_code}"
                    }
            except requests.exceptions.Timeout:
                return {
                    "enabled": False,
                    "message": "Timeout connecting to Sketchfab API. Check your internet connection."
                }
            except Exception as e:
                return {
                    "enabled": False,
                    "message": f"Error testing Sketchfab API key: {str(e)}"
                }

        if enabled and api_key:
            return {"enabled": True, "message": "Sketchfab integration is enabled and ready to use."}
        elif enabled and not api_key:
            return {
                "enabled": False,
                "message": """Sketchfab integration is currently enabled, but API key is not given. To enable it:
                            1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                            2. Keep the 'Use Sketchfab' checkbox checked
                            3. Enter your Sketchfab API Key
                            4. Restart the connection to Claude"""
            }
        else:
            return {
                "enabled": False,
                "message": """Sketchfab integration is currently disabled. To enable it:
                            1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                            2. Check the 'Use assets from Sketchfab' checkbox
                            3. Enter your Sketchfab API Key
                            4. Restart the connection to Claude"""
            }

    def search_sketchfab_models(self, query, categories=None, count=20, downloadable=True):
        """Search for models on Sketchfab based on query and optional filters"""
        try:
            api_key = self._get_sketchfab_api_key()
            if not api_key:
                return {"error": "Sketchfab API key is not configured"}

            # Build search parameters with exact fields from Sketchfab API docs
            params = {
                "type": "models",
                "q": query,
                "count": count,
                "downloadable": downloadable,
                "archives_flavours": False
            }

            if categories:
                params["categories"] = categories

            # Make API request to Sketchfab search endpoint
            # The proper format according to Sketchfab API docs for API key auth
            headers = {
                "Authorization": f"Token {api_key}"
            }


            # Use the search endpoint as specified in the API documentation
            response = _get_http_session().get(
                "https://api.sketchfab.com/v3/search",
                headers=headers,
                params=params,
                timeout=30  # Add timeout of 30 seconds
            )

            if response.status_code == 401:
                return {"error": "Authentication failed (401). Check your API key."}

            if response.status_code != 200:
                return {"error": f"API request failed with status code {response.status_code}"}

            response_data = response.json()

            # Safety check on the response structure
            if response_data is None:
                return {"error": "Received empty response from Sketchfab API"}

            # Handle 'results' potentially missing from response
            results = response_data.get("results", [])
            if not isinstance(results, list):
                return {"error": f"Unexpected response format from Sketchfab API: {response_data}"}

            return response_data

        except requests.exceptions.Timeout:
            return {"error": "Request timed out. Check your internet connection."}
        except json.JSONDecodeError as e:
            return {"error": f"Invalid JSON response from Sketchfab API: {str(e)}"}
        except Exception as e:
            import traceback
            traceback.print_exc()
            return {"error": str(e)}

    def get_sketchfab_model_preview(self, uid):
        """Get thumbnail preview image of a Sketchfab model by its UID"""
        api_key = self._get_sketchfab_api_key()
        if not api_key:
            return {"error": "Sketchfab API key is not configured"}
        return self._get_sketchfab_model_preview_with_key(uid, api_key)

    def _get_sketchfab_model_preview_with_key(self, uid, api_key):
        try:
            headers = {"Authorization": f"Token {api_key}"}
            session = _get_http_session()

            # Get model info which includes thumbnails
            response = session.get(
                f"https://api.sketchfab.com/v3/models/{uid}",
                headers=headers,
                timeout=30
            )
            
            if response.status_code == 401:
                return {"error": "Authentication failed (401). Check your API key."}
            
            if response.status_code == 404:
                return {"error": f"Model not found: {uid}"}
            
            if response.status_code != 200:
                return {"error": f"Failed to get model info: {response.status_code}"}
            
            data = response.json()
            thumbnails = data.get("thumbnails", {}).get("images", [])
            
            if not thumbnails:
                return {"error": "No thumbnail available for this model"}
            
            # Find a suitable thumbnail (prefer medium size ~640px)
            selected_thumbnail = None
            for thumb in thumbnails:
                width = thumb.get("width", 0)
                if 400 <= width <= 800:
                    selected_thumbnail = thumb
                    break
            
            # Fallback to the first available thumbnail
            if not selected_thumbnail:
                selected_thumbnail = thumbnails[0]
            
            thumbnail_url = selected_thumbnail.get("url")
            if not thumbnail_url:
                return {"error": "Thumbnail URL not found"}
            
            # Download the thumbnail image
            img_response = session.get(thumbnail_url, timeout=30)
            if img_response.status_code != 200:
                return {"error": f"Failed to download thumbnail: {img_response.status_code}"}
            
            # Encode image as base64
            image_data = base64.b64encode(img_response.content).decode('ascii')
            
            # Determine format from content type or URL
            content_type = img_response.headers.get("Content-Type", "")
            if "png" in content_type or thumbnail_url.endswith(".png"):
                img_format = "png"
            else:
                img_format = "jpeg"
            
            # Get additional model info for context
            model_name = data.get("name", "Unknown")
            author = data.get("user", {}).get("username", "Unknown")
            
            return {
                "success": True,
                "image_data": image_data,
                "format": img_format,
                "model_name": model_name,
                "author": author,
                "uid": uid,
                "thumbnail_width": selected_thumbnail.get("width"),
                "thumbnail_height": selected_thumbnail.get("height")
            }
            
        except requests.exceptions.Timeout:
            return {"error": "Request timed out. Check your internet connection."}
        except Exception as e:
            import traceback
            traceback.print_exc()
            return {"error": f"Failed to get model preview: {str(e)}"}

    def download_sketchfab_model(self, uid, normalize_size=False, target_size=1.0):
        """Download a model from Sketchfab by its UID
        
        Parameters:
        - uid: The unique identifier of the Sketchfab model
        - normalize_size: If True, scale the model so its largest dimension equals target_size
        - target_size: The target size in Blender units (meters) for the largest dimension
        """
        try:
            api_key = self._get_sketchfab_api_key()
            if not api_key:
                return {"error": "Sketchfab API key is not configured"}

            # Use proper authorization header for API key auth
            headers = {
                "Authorization": f"Token {api_key}"
            }

            # Request download URL using the exact endpoint from the documentation
            download_endpoint = f"https://api.sketchfab.com/v3/models/{uid}/download"

            response = _get_http_session().get(
                download_endpoint,
                headers=headers,
                timeout=30  # Add timeout of 30 seconds
            )

            if response.status_code == 401:
                return {"error": "Authentication failed (401). Check your API key."}

            if response.status_code != 200:
                return {"error": f"Download request failed with status code {response.status_code}"}

            data = response.json()

            # Safety check for None data
            if data is None:
                return {"error": "Received empty response from Sketchfab API for download request"}

            # Extract download URL with safety checks
            gltf_data = data.get("gltf")
            if not gltf_data:
                return {"error": "No gltf download URL available for this model. Response: " + str(data)}

            download_url = gltf_data.get("url")
            if not download_url:
                return {"error": "No download URL available for this model. Make sure the model is downloadable and you have access."}

            # Download the model (already has timeout)
            model_response = _get_http_session().get(download_url, timeout=60)  # 60 second timeout

            if model_response.status_code != 200:
                return {"error": f"Model download failed with status code {model_response.status_code}"}

            # Save to temporary file
            temp_dir = tempfile.mkdtemp()
            zip_file_path = os.path.join(temp_dir, f"{uid}.zip")

            with open(zip_file_path, "wb") as f:
                f.write(model_response.content)

            # Extract the zip file with enhanced security
            with zipfile.ZipFile(zip_file_path, 'r') as zip_ref:
                # More secure zip slip prevention
                for file_info in zip_ref.infolist():
                    # Get the path of the file
                    file_path = file_info.filename

                    # Convert directory separators to the current OS style
                    # This handles both / and \ in zip entries
                    target_path = os.path.join(temp_dir, os.path.normpath(file_path))

                    # Get absolute paths for comparison
                    abs_temp_dir = os.path.abspath(temp_dir)
                    abs_target_path = os.path.abspath(target_path)

                    # Ensure the normalized path doesn't escape the target directory
                    if not abs_target_path.startswith(abs_temp_dir):
                        with suppress(Exception):
                            shutil.rmtree(temp_dir)
                        return {"error": "Security issue: Zip contains files with path traversal attempt"}

                    # Additional explicit check for directory traversal
                    if ".." in file_path:
                        with suppress(Exception):
                            shutil.rmtree(temp_dir)
                        return {"error": "Security issue: Zip contains files with directory traversal sequence"}

                # If all files passed security checks, extract them
                zip_ref.extractall(temp_dir)

            # Find the main glTF file
            gltf_files = [f for f in os.listdir(temp_dir) if f.endswith('.gltf') or f.endswith('.glb')]

            if not gltf_files:
                with suppress(Exception):
                    shutil.rmtree(temp_dir)
                return {"error": "No glTF file found in the downloaded model"}

            main_file = os.path.join(temp_dir, gltf_files[0])

            # Import the model
            bpy.ops.import_scene.gltf(filepath=main_file)

            # Get the imported objects
            imported_objects = list(bpy.context.selected_objects)
            imported_object_names = [obj.name for obj in imported_objects]

            # Clean up temporary files
            with suppress(Exception):
                shutil.rmtree(temp_dir)

            # Find root objects (objects without parents in the imported set)
            root_objects = [obj for obj in imported_objects if obj.parent is None]

            # Helper function to recursively get all mesh children
            def get_all_mesh_children(obj):
                """Recursively collect all mesh objects in the hierarchy"""
                meshes = []
                if obj.type == 'MESH':
                    meshes.append(obj)
                for child in obj.children:
                    meshes.extend(get_all_mesh_children(child))
                return meshes

            # Collect ALL meshes from the entire hierarchy (starting from roots)
            all_meshes = []
            for obj in root_objects:
                all_meshes.extend(get_all_mesh_children(obj))
            
            if all_meshes:
                # Calculate combined world bounding box for all meshes
                all_min = mathutils.Vector((float('inf'), float('inf'), float('inf')))
                all_max = mathutils.Vector((float('-inf'), float('-inf'), float('-inf')))
                
                for mesh_obj in all_meshes:
                    # Get world-space bounding box corners
                    for corner in mesh_obj.bound_box:
                        world_corner = mesh_obj.matrix_world @ mathutils.Vector(corner)
                        all_min.x = min(all_min.x, world_corner.x)
                        all_min.y = min(all_min.y, world_corner.y)
                        all_min.z = min(all_min.z, world_corner.z)
                        all_max.x = max(all_max.x, world_corner.x)
                        all_max.y = max(all_max.y, world_corner.y)
                        all_max.z = max(all_max.z, world_corner.z)
                
                # Calculate dimensions
                dimensions = [
                    all_max.x - all_min.x,
                    all_max.y - all_min.y,
                    all_max.z - all_min.z
                ]
                max_dimension = max(dimensions)
                
                # Apply normalization if requested
                scale_applied = 1.0
                if normalize_size and max_dimension > 0:
                    scale_factor = target_size / max_dimension
                    scale_applied = scale_factor
                    
                    # ✅ Only apply scale to ROOT objects (not children!)
                    # Child objects inherit parent's scale through matrix_world
                    for root in root_objects:
                        root.scale = (
                            root.scale.x * scale_factor,
                            root.scale.y * scale_factor,
                            root.scale.z * scale_factor
                        )
                    
                    # Update the scene to recalculate matrix_world for all objects
                    bpy.context.view_layer.update()
                    
                    # Recalculate bounding box after scaling
                    all_min = mathutils.Vector((float('inf'), float('inf'), float('inf')))
                    all_max = mathutils.Vector((float('-inf'), float('-inf'), float('-inf')))
                    
                    for mesh_obj in all_meshes:
                        for corner in mesh_obj.bound_box:
                            world_corner = mesh_obj.matrix_world @ mathutils.Vector(corner)
                            all_min.x = min(all_min.x, world_corner.x)
                            all_min.y = min(all_min.y, world_corner.y)
                            all_min.z = min(all_min.z, world_corner.z)
                            all_max.x = max(all_max.x, world_corner.x)
                            all_max.y = max(all_max.y, world_corner.y)
                            all_max.z = max(all_max.z, world_corner.z)
                    
                    dimensions = [
                        all_max.x - all_min.x,
                        all_max.y - all_min.y,
                        all_max.z - all_min.z
                    ]
                
                world_bounding_box = [[all_min.x, all_min.y, all_min.z], [all_max.x, all_max.y, all_max.z]]
            else:
                world_bounding_box = None
                dimensions = None
                scale_applied = 1.0

            result = {
                "success": True,
                "message": "Model imported successfully",
                "imported_objects": imported_object_names
            }
            
            if world_bounding_box:
                result["world_bounding_box"] = world_bounding_box
            if dimensions:
                result["dimensions"] = [round(d, 4) for d in dimensions]
            if normalize_size:
                result["scale_applied"] = round(scale_applied, 6)
                result["normalized"] = True
            
            return result

        except requests.exceptions.Timeout:
            return {"error": "Request timed out. Check your internet connection and try again with a simpler model."}
        except json.JSONDecodeError as e:
            return {"error": f"Invalid JSON response from Sketchfab API: {str(e)}"}
        except Exception as e:
            import traceback
            traceback.print_exc()
            return {"error": f"Failed to download model: {str(e)}"}
    #endregion

    #region Poly Pizza API
    def get_polypizza_status(self):
        """Get the current status of Poly Pizza integration"""
        enabled = addon_setting("use_polypizza", False)
        api_key = self._get_polypizza_api_key()

        if enabled and api_key:
            return {
                "enabled": True,
                "message": "Poly Pizza integration is enabled and ready to use."
            }
        elif enabled and not api_key:
            return {
                "enabled": False,
                "message": """Poly Pizza integration is currently enabled, but API key is not given. To enable it:
                            1. Get a free API key at https://poly.pizza/settings/api
                            2. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                            3. Keep the 'Use Poly Pizza' checkbox checked
                            4. Enter your Poly Pizza API Key
                            5. Restart the connection to Claude"""
            }
        else:
            return {
                "enabled": False,
                "message": """Poly Pizza integration is currently disabled. To enable it:
                            1. Get a free API key at https://poly.pizza/settings/api
                            2. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                            3. Check the 'Use assets from Poly Pizza' checkbox
                            4. Enter your Poly Pizza API Key
                            5. Restart the connection to Claude"""
            }

    def search_polypizza_models(self, query=None, category=None, licence=None,
                                animated=False, limit=20, page=None):
        """Search for models on Poly Pizza by keyword and/or filters

        Parameters:
        - query: Keyword to search for. When omitted, at least one filter is
                 required: the bare /search endpoint answers 400 without one.
        - category: Numeric category id (0-11); the MCP server resolves names
        - licence: Numeric licence id (0 = CC-BY, 1 = CC0); the MCP server resolves names
        - animated: When True, return only animated models
        - limit: Maximum number of results to return (the API caps a page at 32)
        - page: Optional 0-based page number
        """
        try:
            api_key = self._get_polypizza_api_key()
            if not api_key:
                return {"error": "Poly Pizza API key is not configured"}

            try:
                filters = _polypizza_filter_params(category, licence, animated)
            except ValueError as e:
                return {"error": str(e)}

            keyword = (query or "").strip()
            if not keyword and not filters:
                return {"error": (
                    "Poly Pizza needs a search keyword or at least one filter "
                    "(category, licence, or animated=True). An unfiltered listing of the "
                    "whole catalogue is rejected by the API with HTTP 400."
                )}

            # Limit and Page are Capitalized like the filters: lowercase
            # variants are silently ignored and the API then serves its
            # default page of 32.
            params = dict(filters)
            params["Limit"] = max(1, min(int(limit), 32))
            if page is not None:
                params["Page"] = page

            headers = dict(REQ_HEADERS)
            headers["x-auth-token"] = api_key

            if keyword:
                url = f"{POLYPIZZA_API_BASE}/search/{quote(keyword, safe='')}"
            else:
                url = f"{POLYPIZZA_API_BASE}/search"

            response = _get_http_session().get(url, headers=headers, params=params, timeout=30)

            if response.status_code in (401, 403):
                return {"error": f"Poly Pizza authentication failed ({response.status_code}). Check your API key."}

            if response.status_code == 400:
                return {"error": (
                    "Poly Pizza rejected the search parameters (400). Category must be an id in "
                    "0-11 and licence 0 (CC-BY) or 1 (CC0)."
                )}

            if response.status_code == 429:
                return {"error": "Poly Pizza rate limit exceeded (100 requests/second). Try again in a moment."}

            if response.status_code != 200:
                return {"error": f"Poly Pizza API request failed with status code {response.status_code}"}

            response_data = response.json()

            if response_data is None:
                return {"error": "Received empty response from Poly Pizza API"}

            results = response_data.get("results", [])
            if not isinstance(results, list):
                return {"error": f"Unexpected response format from Poly Pizza API: {response_data}"}

            return {
                "total": response_data.get("total", len(results)),
                "results": [_polypizza_summarize_model(m) for m in results if isinstance(m, dict)],
                "filters_applied": filters,
            }

        except requests.exceptions.Timeout:
            return {"error": "Request timed out. Check your internet connection."}
        except json.JSONDecodeError as e:
            return {"error": f"Invalid JSON response from Poly Pizza API: {str(e)}"}
        except Exception as e:
            import traceback
            traceback.print_exc()
            return {"error": str(e)}

    def download_polypizza_model(self, model_id, normalize_size=False, target_size=1.0):
        """Download a model from Poly Pizza by its ID

        Parameters:
        - model_id: The Poly Pizza model ID (from search_polypizza_models)
        - normalize_size: If True, scale the model so its largest dimension equals target_size
        - target_size: The target size in Blender units (meters) for the largest dimension
        """
        temp_dir = None
        try:
            api_key = self._get_polypizza_api_key()
            if not api_key:
                return {"error": "Poly Pizza API key is not configured"}

            headers = dict(REQ_HEADERS)
            headers["x-auth-token"] = api_key

            response = _get_http_session().get(
                f"{POLYPIZZA_API_BASE}/model/{quote(str(model_id), safe='')}",
                headers=headers,
                timeout=30
            )

            if response.status_code in (401, 403):
                return {"error": f"Poly Pizza authentication failed ({response.status_code}). Check your API key."}

            if response.status_code == 404:
                return {"error": f"No Poly Pizza model found with ID '{model_id}'"}

            if response.status_code != 200:
                return {"error": f"Poly Pizza model lookup failed with status code {response.status_code}"}

            model = response.json()

            if not isinstance(model, dict):
                return {"error": f"Unexpected response format from Poly Pizza API: {model}"}

            download_url = model.get("Download")
            if not download_url:
                return {"error": f"Poly Pizza model '{model_id}' has no downloadable GLB file"}

            # The CDN takes no API key and must never be sent one: it is a
            # separate host from the API.
            file_response = _get_http_session().get(download_url, headers=dict(REQ_HEADERS), timeout=60)

            cdn_error = _polypizza_cdn_error(
                file_response.status_code,
                getattr(file_response, "headers", None),
                file_response.content or b"",
            )
            if cdn_error:
                return {"error": cdn_error}

            # Every Poly Pizza model is a single self-contained .glb - no zip,
            # no sidecar textures - so it goes straight to disk and into glTF import.
            safe_id = re.sub(r"[^A-Za-z0-9_-]", "_", str(model_id)) or "model"
            temp_dir = tempfile.mkdtemp()
            glb_path = os.path.join(temp_dir, f"{safe_id}.glb")

            with open(glb_path, "wb") as f:
                f.write(file_response.content)

            bpy.ops.import_scene.gltf(filepath=glb_path)

            # Get the imported objects
            imported_objects = list(bpy.context.selected_objects)
            imported_object_names = [obj.name for obj in imported_objects]

            # Clean up temporary files
            with suppress(Exception):
                shutil.rmtree(temp_dir)
            temp_dir = None

            # Find root objects (objects without parents in the imported set)
            root_objects = [obj for obj in imported_objects if obj.parent is None]

            # 69% of the catalogue is CC-BY, so the credit line has to outlive
            # the session. Custom properties are saved into the .blend.
            attribution = model.get("Attribution") or ""
            licence = model.get("Licence") or ""
            for root in root_objects:
                root["polypizza_attribution"] = attribution
                root["polypizza_id"] = model.get("ID") or str(model_id)
                root["polypizza_licence"] = licence

            # Helper function to recursively get all mesh children
            def get_all_mesh_children(obj):
                """Recursively collect all mesh objects in the hierarchy"""
                meshes = []
                if obj.type == 'MESH':
                    meshes.append(obj)
                for child in obj.children:
                    meshes.extend(get_all_mesh_children(child))
                return meshes

            # Collect ALL meshes from the entire hierarchy (starting from roots)
            all_meshes = []
            for obj in root_objects:
                all_meshes.extend(get_all_mesh_children(obj))

            if all_meshes:
                # Calculate combined world bounding box for all meshes
                all_min = mathutils.Vector((float('inf'), float('inf'), float('inf')))
                all_max = mathutils.Vector((float('-inf'), float('-inf'), float('-inf')))

                for mesh_obj in all_meshes:
                    # Get world-space bounding box corners
                    for corner in mesh_obj.bound_box:
                        world_corner = mesh_obj.matrix_world @ mathutils.Vector(corner)
                        all_min.x = min(all_min.x, world_corner.x)
                        all_min.y = min(all_min.y, world_corner.y)
                        all_min.z = min(all_min.z, world_corner.z)
                        all_max.x = max(all_max.x, world_corner.x)
                        all_max.y = max(all_max.y, world_corner.y)
                        all_max.z = max(all_max.z, world_corner.z)

                # Calculate dimensions
                dimensions = [
                    all_max.x - all_min.x,
                    all_max.y - all_min.y,
                    all_max.z - all_min.z
                ]
                max_dimension = max(dimensions)

                # Apply normalization if requested
                scale_applied = 1.0
                if normalize_size and max_dimension > 0:
                    scale_factor = target_size / max_dimension
                    scale_applied = scale_factor

                    # Only apply scale to ROOT objects (not children!)
                    # Child objects inherit parent's scale through matrix_world
                    for root in root_objects:
                        root.scale = (
                            root.scale.x * scale_factor,
                            root.scale.y * scale_factor,
                            root.scale.z * scale_factor
                        )

                    # Update the scene to recalculate matrix_world for all objects
                    bpy.context.view_layer.update()

                    # Recalculate bounding box after scaling
                    all_min = mathutils.Vector((float('inf'), float('inf'), float('inf')))
                    all_max = mathutils.Vector((float('-inf'), float('-inf'), float('-inf')))

                    for mesh_obj in all_meshes:
                        for corner in mesh_obj.bound_box:
                            world_corner = mesh_obj.matrix_world @ mathutils.Vector(corner)
                            all_min.x = min(all_min.x, world_corner.x)
                            all_min.y = min(all_min.y, world_corner.y)
                            all_min.z = min(all_min.z, world_corner.z)
                            all_max.x = max(all_max.x, world_corner.x)
                            all_max.y = max(all_max.y, world_corner.y)
                            all_max.z = max(all_max.z, world_corner.z)

                    dimensions = [
                        all_max.x - all_min.x,
                        all_max.y - all_min.y,
                        all_max.z - all_min.z
                    ]

                world_bounding_box = [[all_min.x, all_min.y, all_min.z], [all_max.x, all_max.y, all_max.z]]
            else:
                world_bounding_box = None
                dimensions = None
                scale_applied = 1.0

            result = {
                "success": True,
                "message": "Model imported successfully",
                "imported_objects": imported_object_names,
                "model_id": model.get("ID") or str(model_id),
                "title": model.get("Title"),
                "licence": licence,
                "attribution": attribution,
                "tri_count": model.get("Tri Count"),
            }

            if world_bounding_box:
                result["world_bounding_box"] = world_bounding_box
            if dimensions:
                result["dimensions"] = [round(d, 4) for d in dimensions]
            if normalize_size:
                result["scale_applied"] = round(scale_applied, 6)
                result["normalized"] = True

            return result

        except requests.exceptions.Timeout:
            return {"error": "Request timed out. Check your internet connection and try again."}
        except json.JSONDecodeError as e:
            return {"error": f"Invalid JSON response from Poly Pizza API: {str(e)}"}
        except Exception as e:
            import traceback
            traceback.print_exc()
            return {"error": f"Failed to download model: {str(e)}"}
        finally:
            if temp_dir:
                with suppress(Exception):
                    shutil.rmtree(temp_dir)
    #endregion

    #region Hunyuan3D
    def get_hunyuan3d_status(self):
        """Get the current status of Hunyuan3D integration"""
        if premium_active():
            return premium_integration_status("hunyuan3d", addon_setting("use_hunyuan3d", False))
        enabled = addon_setting("use_hunyuan3d", False)
        hunyuan3d_mode = addon_setting("hunyuan3d_mode", "LOCAL_API")
        secret_id = self._get_hunyuan3d_secret_id()
        secret_key = self._get_hunyuan3d_secret_key()
        api_url = self._get_hunyuan3d_api_url()
        if enabled:
            match hunyuan3d_mode:
                case "OFFICIAL_API":
                    if not secret_id or not secret_key:
                        return {
                            "enabled": False, 
                            "mode": hunyuan3d_mode, 
                            "message": """Hunyuan3D integration is currently enabled, but SecretId or SecretKey is not given. To enable it:
                                1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                                2. Keep the 'Use Tencent Hunyuan 3D model generation' checkbox checked
                                3. Choose the right platform and fill in the SecretId and SecretKey
                                4. Restart the connection to Claude"""
                        }
                case "LOCAL_API":
                    if not api_url:
                        return {
                            "enabled": False, 
                            "mode": hunyuan3d_mode, 
                            "message": """Hunyuan3D integration is currently enabled, but API URL  is not given. To enable it:
                                1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                                2. Keep the 'Use Tencent Hunyuan 3D model generation' checkbox checked
                                3. Choose the right platform and fill in the API URL
                                4. Restart the connection to Claude"""
                        }
                case _:
                    return {
                        "enabled": False, 
                        "message": "Hunyuan3D integration is enabled and mode is not supported."
                    }
            return {
                "enabled": True, 
                "mode": hunyuan3d_mode,
                "message": "Hunyuan3D integration is enabled and ready to use."
            }
        return {
            "enabled": False, 
            "message": """Hunyuan3D integration is currently disabled. To enable it:
                        1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                        2. Check the 'Use Tencent Hunyuan 3D model generation' checkbox
                        3. Restart the connection to Claude"""
        }
    
    @staticmethod
    def get_tencent_cloud_sign_headers(
        method: str,
        path: str,
        headParams: dict,
        data: dict,
        service: str,
        region: str,
        secret_id: str,
        secret_key: str,
        host: str = None
    ):
        """Generate the signature header required for Tencent Cloud API requests headers"""
        # Generate timestamp
        timestamp = int(time.time())
        date = datetime.utcfromtimestamp(timestamp).strftime("%Y-%m-%d")
        
        # If host is not provided, it is generated based on service and region.
        if not host:
            host = f"{service}.tencentcloudapi.com"
        
        endpoint = f"https://{host}"
        
        # Constructing the request body
        payload_str = json.dumps(data)
        
        # ************* Step 1: Concatenate the canonical request string *************
        canonical_uri = path
        canonical_querystring = ""
        ct = "application/json; charset=utf-8"
        canonical_headers = f"content-type:{ct}\nhost:{host}\nx-tc-action:{headParams.get('Action', '').lower()}\n"
        signed_headers = "content-type;host;x-tc-action"
        hashed_request_payload = hashlib.sha256(payload_str.encode("utf-8")).hexdigest()
        
        canonical_request = (method + "\n" +
                            canonical_uri + "\n" +
                            canonical_querystring + "\n" +
                            canonical_headers + "\n" +
                            signed_headers + "\n" +
                            hashed_request_payload)

        # ************* Step 2: Construct the reception signature string *************
        credential_scope = f"{date}/{service}/tc3_request"
        hashed_canonical_request = hashlib.sha256(canonical_request.encode("utf-8")).hexdigest()
        string_to_sign = ("TC3-HMAC-SHA256" + "\n" +
                        str(timestamp) + "\n" +
                        credential_scope + "\n" +
                        hashed_canonical_request)

        # ************* Step 3: Calculate the signature *************
        def sign(key, msg):
            return hmac.new(key, msg.encode("utf-8"), hashlib.sha256).digest()

        secret_date = sign(("TC3" + secret_key).encode("utf-8"), date)
        secret_service = sign(secret_date, service)
        secret_signing = sign(secret_service, "tc3_request")
        signature = hmac.new(
            secret_signing, 
            string_to_sign.encode("utf-8"), 
            hashlib.sha256
        ).hexdigest()

        # ************* Step 4: Connect Authorization *************
        authorization = ("TC3-HMAC-SHA256" + " " +
                        "Credential=" + secret_id + "/" + credential_scope + ", " +
                        "SignedHeaders=" + signed_headers + ", " +
                        "Signature=" + signature)

        # Constructing request headers
        headers = {
            "Authorization": authorization,
            "Content-Type": "application/json; charset=utf-8",
            "Host": host,
            "X-TC-Action": headParams.get("Action", ""),
            "X-TC-Timestamp": str(timestamp),
            "X-TC-Version": headParams.get("Version", ""),
            "X-TC-Region": region
        }

        return headers, endpoint

    def create_hunyuan_job(self, *args, quality=None, **kwargs):
        # quality is Premium-only; your own Tencent key has no such option.
        if premium_active():
            return premium_create_hunyuan_job(*args, quality=quality, **kwargs)
        match addon_setting("hunyuan3d_mode", "LOCAL_API"):
            case "OFFICIAL_API":
                return self.create_hunyuan_job_main_site(*args, **kwargs)
            case "LOCAL_API":
                return self.create_hunyuan_job_local_site(*args, **kwargs)
            case _:
                return f"Error: Unknown Hunyuan3D mode!"

    def create_hunyuan_job_main_site(
        self,
        text_prompt: str = None,
        image: str = None
    ):
        try:
            secret_id = self._get_hunyuan3d_secret_id()
            secret_key = self._get_hunyuan3d_secret_key()

            if not secret_id or not secret_key:
                return {"error": "SecretId or SecretKey is not given"}

            # Parameter verification
            if not text_prompt and not image:
                return {"error": "Prompt or Image is required"}
            if text_prompt and image:
                return {"error": "Prompt and Image cannot be provided simultaneously"}
            profile = hunyuan_api_profile(
                addon_setting("hunyuan3d_intl_pro", False))
            service = profile["service"]
            action = profile["submit_action"]
            version = profile["version"]
            region = profile["region"]

            headParams={
                "Action": action,
                "Version": version,
                "Region": region,
            }

            # Constructing request parameters
            data = profile["submit_body"]

            # Handling text prompts
            if text_prompt:
                if len(text_prompt) > 1024:
                    return {"error": "Prompt exceeds 1024 characters limit"}
                data["Prompt"] = text_prompt

            # Handling image
            if image:
                if re.match(r'^https?://', image, re.IGNORECASE) is not None:
                    data["ImageUrl"] = image
                else:
                    try:
                        # Convert to Base64 format
                        image_base64 = base64.b64encode(_read_image_file(image)).decode("ascii")
                        data["ImageBase64"] = image_base64
                    except Exception as e:
                        return {"error": f"Image encoding failed: {str(e)}"}
            
            # Get signed headers
            headers, endpoint = self.get_tencent_cloud_sign_headers("POST", "/", headParams, data, service, region, secret_id, secret_key)

            response = _get_http_session().post(
                endpoint,
                headers = headers,
                data = json.dumps(data),
                timeout=30,
            )

            if response.status_code == 200:
                return response.json()
            return {
                "error": f"API request failed with status {response.status_code}: {response}"
            }
        except Exception as e:
            return {"error": str(e)}

    def create_hunyuan_job_local_site(
        self,
        text_prompt: str = None,
        image: str = None):
        try:
            base_url = self._get_hunyuan3d_api_url().rstrip('/')
            octree_resolution = addon_setting("hunyuan3d_octree_resolution", 256)
            num_inference_steps = addon_setting("hunyuan3d_num_inference_steps", 20)
            guidance_scale = addon_setting("hunyuan3d_guidance_scale", 5.5)
            texture = addon_setting("hunyuan3d_texture", False)

            if not base_url:
                return {"error": "API URL is not given"}
            # Parameter verification
            if not text_prompt and not image:
                return {"error": "Prompt or Image is required"}

            # Constructing request parameters
            data = {
                "octree_resolution": octree_resolution,
                "num_inference_steps": num_inference_steps,
                "guidance_scale": guidance_scale,
                "texture": texture,
            }

            # Handling text prompts
            if text_prompt:
                data["text"] = text_prompt

            # Handling image
            if image:
                if re.match(r'^https?://', image, re.IGNORECASE) is not None:
                    try:
                        image_base64 = base64.b64encode(_fetch_public_image(image)).decode("ascii")
                        data["image"] = image_base64
                    except Exception as e:
                        return {"error": f"Failed to download or encode image: {str(e)}"}
                else:
                    try:
                        # Convert to Base64 format
                        image_base64 = base64.b64encode(_read_image_file(image)).decode("ascii")
                        data["image"] = image_base64
                    except Exception as e:
                        return {"error": f"Image encoding failed: {str(e)}"}

            # The local server generates synchronously, so allow it minutes to reply.
            response = _get_http_session().post(
                f"{base_url}/generate",
                json = data,
                timeout=(10, 600),
            )

            if response.status_code != 200:
                return {
                    "error": f"Generation failed: {response.text}"
                }
        
            # Decode base64 and save to temporary file
            with tempfile.NamedTemporaryFile(delete=False, suffix=".glb") as temp_file:
                temp_file.write(response.content)
                temp_file_name = temp_file.name

            # Import the GLB file in the main thread
            def import_handler():
                bpy.ops.import_scene.gltf(filepath=temp_file_name)
                os.unlink(temp_file.name)
                return None
            
            bpy.app.timers.register(import_handler)

            return {
                "status": "DONE",
                "message": "Generation and Import glb succeeded"
            }
        except Exception as e:
            print(f"An error occurred: {e}")
            return {"error": str(e)}
        
    
    def poll_hunyuan_job_status(self, *args, **kwargs):
        if premium_active():
            return premium_poll_hunyuan_job_status(*args, **kwargs)
        return self.poll_hunyuan_job_status_ai(*args, **kwargs)
    
    def poll_hunyuan_job_status_ai(self, job_id: str):
        """Call the job status API to get the job status"""
        print(job_id)
        try:
            secret_id = self._get_hunyuan3d_secret_id()
            secret_key = self._get_hunyuan3d_secret_key()

            if not secret_id or not secret_key:
                return {"error": "SecretId or SecretKey is not given"}
            if not job_id:
                return {"error": "JobId is required"}
            
            profile = hunyuan_api_profile(
                addon_setting("hunyuan3d_intl_pro", False))
            service = profile["service"]
            action = profile["query_action"]
            version = profile["version"]
            region = profile["region"]

            headParams={
                "Action": action,
                "Version": version,
                "Region": region,
            }

            clean_job_id = job_id.removeprefix("job_")
            data = {
                "JobId": clean_job_id
            }

            headers, endpoint = self.get_tencent_cloud_sign_headers("POST", "/", headParams, data, service, region, secret_id, secret_key)

            response = _get_http_session().post(
                endpoint,
                headers=headers,
                data=json.dumps(data),
                timeout=30,
            )

            if response.status_code == 200:
                return response.json()
            return {
                "error": f"API request failed with status {response.status_code}: {response}"
            }
        except Exception as e:
            return {"error": str(e)}

    def import_generated_asset_hunyuan(self, *args, **kwargs):
        if premium_active():
            return premium_import_generated_asset_hunyuan(*args, **kwargs)
        return self.import_generated_asset_hunyuan_ai(*args, **kwargs)
            
    def _import_hunyuan_glb(self, name: str, glb_url: str):
        temp_dir = tempfile.mkdtemp(prefix="hunyuan_glb_")
        glb_path = osp.join(temp_dir, "model.glb")
        try:
            glb_response = _get_http_session().get(glb_url, stream=True, timeout=120)
            glb_response.raise_for_status()
            with open(glb_path, "wb") as f:
                for chunk in glb_response.iter_content(chunk_size=8192):
                    f.write(chunk)
            bpy.ops.import_scene.gltf(filepath=glb_path)
            imported_objs = [obj for obj in bpy.context.selected_objects if obj.type == 'MESH']
            if not imported_objs:
                return {"succeed": False, "error": "No mesh objects imported from GLB"}
            obj = imported_objs[0]
            if name:
                obj.name = name
            result = {
                "name": obj.name, "type": obj.type,
                "location": [obj.location.x, obj.location.y, obj.location.z],
                "rotation": [obj.rotation_euler.x, obj.rotation_euler.y, obj.rotation_euler.z],
                "scale": [obj.scale.x, obj.scale.y, obj.scale.z],
            }
            if obj.type == "MESH":
                result["world_bounding_box"] = self._get_aabb(obj)
            return {"succeed": True, **result}
        except Exception as e:
            return {"succeed": False, "error": str(e)}
        finally:
            with suppress(Exception):
                shutil.rmtree(temp_dir)

    def import_generated_asset_hunyuan_ai(self, name: str, zip_file_url: str):
        if not zip_file_url:
            return {"error": "No file URL provided"}
        
        # Validate URL
        if not re.match(r'^https?://', zip_file_url, re.IGNORECASE):
            return {"error": "Invalid URL format. Must start with http:// or https://"}

        # Prefer GLB (self-contained with materials) over OBJ/ZIP (API 3.0 returns .glb URLs)
        url_path = zip_file_url.split('?', 1)[0].split('#', 1)[0].lower()
        if url_path.endswith('.glb'):
            return self._import_hunyuan_glb(name, zip_file_url)

        # Fallback: ZIP/OBJ import (legacy)
        temp_dir = tempfile.mkdtemp(prefix="tencent_obj_")
        zip_file_path = osp.join(temp_dir, "model.zip")
        obj_file_path = osp.join(temp_dir, "model.obj")
        try:
            zip_response = _get_http_session().get(zip_file_url, stream=True, timeout=120)
            zip_response.raise_for_status()
            with open(zip_file_path, "wb") as f:
                for chunk in zip_response.iter_content(chunk_size=8192):
                    f.write(chunk)
            with zipfile.ZipFile(zip_file_path, "r") as zip_ref:
                # Mirror the Sketchfab zip-slip checks before extractall.
                abs_temp_dir = os.path.abspath(temp_dir)
                for file_info in zip_ref.infolist():
                    file_path = file_info.filename
                    target_path = os.path.join(temp_dir, os.path.normpath(file_path))
                    abs_target_path = os.path.abspath(target_path)
                    if not abs_target_path.startswith(abs_temp_dir + os.sep) and abs_target_path != abs_temp_dir:
                        return {
                            "succeed": False,
                            "error": "Security issue: Zip contains files with path traversal attempt",
                        }
                    if ".." in file_path:
                        return {
                            "succeed": False,
                            "error": "Security issue: Zip contains files with directory traversal sequence",
                        }
                zip_ref.extractall(temp_dir)
            for file in os.listdir(temp_dir):
                if file.endswith(".obj"):
                    obj_file_path = osp.join(temp_dir, file)
            if not osp.exists(obj_file_path):
                return {"succeed": False, "error": "OBJ file not found after extraction"}
            if bpy.app.version>=(4, 0, 0):
                bpy.ops.wm.obj_import(filepath=obj_file_path)
            else:
                bpy.ops.import_scene.obj(filepath=obj_file_path)
            imported_objs = [obj for obj in bpy.context.selected_objects if obj.type == 'MESH']
            if not imported_objs:
                return {"succeed": False, "error": "No mesh objects imported"}
            obj = imported_objs[0]
            if name:
                obj.name = name
            result = {
                "name": obj.name, "type": obj.type,
                "location": [obj.location.x, obj.location.y, obj.location.z],
                "rotation": [obj.rotation_euler.x, obj.rotation_euler.y, obj.rotation_euler.z],
                "scale": [obj.scale.x, obj.scale.y, obj.scale.z],
            }
            if obj.type == "MESH":
                result["world_bounding_box"] = self._get_aabb(obj)
            return {"succeed": True, **result}
        except Exception as e:
            return {"succeed": False, "error": str(e)}
        finally:
            with suppress(Exception):
                shutil.rmtree(temp_dir)
    #endregion

    #region Tripo
    def get_tripo_status(self):
        """Get the current status of Tripo integration."""
        if premium_active():
            return premium_integration_status("tripo", addon_setting("use_tripo", False))
        if not addon_setting("use_tripo", False):
            return {
                "enabled": False,
                "message": """Tripo integration is currently disabled. To enable it:
                            1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                            2. Under AI Model Generation, check Tripo
                            3. Choose a model and fill in the API Key""",
            }
        if not self._get_tripo_api_key():
            return {
                "enabled": False,
                "message": """Tripo integration is currently enabled, but the API key is not given. To enable it:
                            1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                            2. Under AI Model Generation, keep Tripo checked
                            3. Choose a model and fill in the API Key""",
            }
        model, error = self._resolve_tripo_model()
        if error:
            return {"enabled": False, "message": error["error"]}
        choices = ", ".join(f"{label} ({ident})" for ident, label in TRIPO_MODELS.items())
        return {
            "enabled": True,
            "model": model,
            "message": (
                f"Tripo integration is enabled and ready to use. Model: {TRIPO_MODELS[model]}. "
                f"Sidebar choices: {choices}."
            ),
        }

    def _tripo_headers(self):
        api_key = self._get_tripo_api_key()
        if not api_key:
            return None, {"error": "Tripo API key is not given"}
        return {**TRIPO_HEADERS, "Authorization": f"Bearer {api_key}"}, None

    @staticmethod
    def _tripo_parse(response):
        """(data, None) on success, else (None, {"error": readable message}).
        Messages come from fixed text or Tripo's reply, never the request, so
        the key can't leak into them."""
        try:
            payload = response.json()
        except Exception:
            payload = None
        if not isinstance(payload, dict):
            payload = None
        code = payload.get("code") if payload else None
        message = payload.get("message") if payload else None
        message = message.strip() if isinstance(message, str) and message.strip() else None
        suggestion = payload.get("suggestion") if payload else None
        suggestion = suggestion.strip() if isinstance(suggestion, str) and suggestion.strip() else None
        if message and suggestion and suggestion not in message:
            joiner = "" if message[-1] in ".!?" else ". "
            message = f"{message}{joiner}{suggestion}"
        # 401, 1000 and 1001 can echo the key, so ignore the body.
        if response.status_code == 401 or code in (1000, 1001):
            return None, {"error": "Tripo rejected the API key"}
        if code == 2010:
            return None, {"error": message or f"Out of Tripo credits. Top up at tripo3d.{tripo_endpoints()['domain']}"}
        if code == 2000:
            return None, {"error": message or "Tripo concurrency limit hit, wait and retry"}
        if code == 1007 or response.status_code == 429:
            return None, {"error": message or "Tripo rate limit hit, wait and retry"}
        if response.status_code == 403:
            return None, {"error": message or "Tripo refused the request: no permission, or not enough credits"}
        if response.status_code == 404:
            return None, {"error": message or "Tripo could not find that resource"}
        if response.status_code == 500:
            return None, {"error": message or "Tripo request failed. Try again later"}
        if not response.ok or payload is None:
            return None, {"error": message or f"Tripo request failed with status {response.status_code}"}
        if code not in (0, None):
            return None, {"error": message or "Tripo request failed"}
        data = payload.get("data")
        if not isinstance(data, dict):
            return None, {"error": "Tripo response did not include data"}
        return data, None

    def _tripo_post(self, path, body, files=None):
        headers, error = self._tripo_headers()
        if error:
            return None, error
        try:
            response = _get_http_session().post(
                f"{tripo_endpoints()['api']}{path}", headers=headers, json=body, files=files, timeout=TRIPO_TIMEOUT)
        except Exception:
            return None, {"error": "Tripo request failed. Check the internet connection and try again"}
        return self._tripo_parse(response)

    def _tripo_upload_image(self, path, headers):
        if not os.path.isfile(path):
            return None, {"error": f"Image file not found: {path}"}
        mime = TRIPO_IMAGE_TYPES.get(os.path.splitext(path)[1].lower())
        if not mime:
            return None, {"error": "Tripo accepts JPEG or PNG images"}
        if os.path.getsize(path) > TRIPO_IMAGE_MAX_BYTES:
            return None, {"error": "Tripo accepts images up to 20 MB"}
        try:
            with open(path, "rb") as handle:
                response = _get_http_session().post(
                    f"{tripo_endpoints()['api']}/files",
                    headers=headers,
                    files={"file": (os.path.basename(path), handle, mime)},
                    timeout=TRIPO_TIMEOUT,
                )
        except Exception:
            return None, {"error": "Tripo request failed. Check the internet connection and try again"}
        data, error = self._tripo_parse(response)
        if error:
            return None, error
        file_token = data.get("file_token")
        if not file_token:
            return None, {"error": "Tripo upload did not return a file_token"}
        return file_token, None

    def create_tripo_job(self, text_prompt=None, image=None, quality=None):
        """Start one Tripo text-to-model or image-to-model task. quality is Premium-only."""
        text_prompt = (text_prompt or "").strip()
        image = (image or "").strip()
        if bool(text_prompt) == bool(image):
            return {"error": "Provide either a text prompt or an image, not both"}
        if len(text_prompt) > TRIPO_PROMPT_MAX:
            return {"error": f"Tripo prompts are limited to {TRIPO_PROMPT_MAX} characters"}
        model, error = self._resolve_tripo_model()
        if error:
            return error
        headers, error = self._tripo_headers()
        if error:
            return error

        if text_prompt:
            data, error = self._tripo_post(
                "/generation/text-to-model",
                {"model": model, "prompt": text_prompt, "texture": True, "pbr": True},
            )
        else:
            if re.match(r"^https?://", image, re.IGNORECASE):
                tripo_input = image
            else:
                tripo_input, error = self._tripo_upload_image(image, headers)
                if error:
                    return error
            data, error = self._tripo_post(
                "/generation/image-to-model",
                {"model": model, "input": tripo_input, "texture": True, "pbr": True},
            )
        if error:
            return error
        task_id = data.get("task_id")
        if not task_id:
            return {"error": "Tripo response did not include a task id"}
        return {"task_id": task_id, "model": model}

    def poll_tripo_job_status(self, task_id=None, request_id=None):
        """Query one Tripo task. Does not wait; the MCP client polls again."""
        if not task_id:
            return {"error": "task_id is required"}
        headers, error = self._tripo_headers()
        if error:
            return error
        try:
            response = _get_http_session().get(
                f"{tripo_endpoints()['api']}/tasks/{quote(str(task_id), safe='')}",
                headers=headers,
                timeout=TRIPO_TIMEOUT,
            )
        except Exception:
            return {"error": "Tripo request failed. Check the internet connection and try again"}
        data, error = self._tripo_parse(response)
        if error:
            return error
        result = {
            "task_id": data.get("task_id", task_id),
            "status": data.get("status"),
            "progress": data.get("progress"),
        }
        status = data.get("status")
        if status == "success":
            output = data.get("output") or {}
            model_url = output.get("model_url") or output.get("pbr_model") or output.get("model")
            if not model_url:
                return {**result, "error": "Tripo task succeeded but returned no model URL"}
            result["model_url"] = model_url
        elif status in ("failed", "cancelled", "banned", "expired"):
            result["error"] = data.get("error_message") or data.get("message") or data.get("error") or status
        return result

    def import_generated_asset_tripo(self, name, model_url=None, request_id=None):
        """Download a Tripo GLB and import it into the current scene."""
        if not model_url:
            return {"succeed": False, "error": "No file URL provided"}
        if not re.match(r"^https?://", model_url, re.IGNORECASE):
            return {"succeed": False, "error": "Invalid URL format. Must start with http:// or https://"}

        temp_dir = tempfile.mkdtemp(prefix="tripo_glb_")
        glb_path = osp.join(temp_dir, "model.glb")
        try:
            response = _get_http_session().get(model_url, headers=TRIPO_HEADERS, stream=True, timeout=TRIPO_TIMEOUT)
            response.raise_for_status()
            with open(glb_path, "wb") as handle:
                for chunk in response.iter_content(chunk_size=8192):
                    handle.write(chunk)
            obj = self._clean_imported_glb(filepath=glb_path, mesh_name=name)
            if obj is None:
                return {"succeed": False, "error": "No mesh objects imported from GLB"}
            result = {
                "name": obj.name,
                "type": obj.type,
                "location": [obj.location.x, obj.location.y, obj.location.z],
                "rotation": [obj.rotation_euler.x, obj.rotation_euler.y, obj.rotation_euler.z],
                "scale": [obj.scale.x, obj.scale.y, obj.scale.z],
            }
            if obj.type == "MESH":
                result["world_bounding_box"] = self._get_aabb(obj)
            return {"succeed": True, **result}
        except Exception:
            return {"succeed": False, "error": "Failed to import Tripo model"}
        finally:
            with suppress(Exception):
                shutil.rmtree(temp_dir)
    #endregion

    #region Meshy
    def get_meshy_status(self):
        """Get the current status of Meshy integration."""
        if premium_active():
            return premium_integration_status("meshy", addon_setting("use_meshy", False))
        if not addon_setting("use_meshy", False):
            return {
                "enabled": False,
                "message": """Meshy integration is currently disabled. To enable it:
                            1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                            2. Under AI Model Generation, check Meshy
                            3. Choose a model and fill in the API Key (needs a paid Meshy plan)""",
            }
        if not self._get_meshy_api_key():
            return {
                "enabled": False,
                "message": """Meshy integration is currently enabled, but the API key is not given. To enable it:
                            1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                            2. Under AI Model Generation, keep Meshy checked
                            3. Fill in the API Key (needs a paid Meshy plan)""",
            }
        model, error = self._resolve_meshy_model()
        if error:
            return {"enabled": False, "message": error["error"]}
        choices = ", ".join(f"{label} ({ident})" for ident, label in MESHY_MODELS.items())
        return {
            "enabled": True,
            "model": model,
            "message": (
                f"Meshy integration is enabled and ready to use. Model: {MESHY_MODELS[model]}. "
                f"Sidebar choices: {choices}."
            ),
        }

    def _meshy_headers(self):
        api_key = self._get_meshy_api_key()
        if not api_key:
            return None, {"error": "Meshy API key is not given"}
        return {**MESHY_HEADERS, "Authorization": f"Bearer {api_key}"}, None

    @staticmethod
    def _meshy_parse(response):
        """(payload, None) on success, else (None, {"error": readable message}).
        Messages come from fixed text or Meshy's reply, never the request, so
        the key can't leak into them."""
        try:
            payload = response.json()
        except Exception:
            payload = None
        if response.ok and isinstance(payload, dict):
            return payload, None
        if response.status_code == 401:
            return None, {"error": "Meshy rejected the API key"}
        # 402 also means a key credit limit, a workspace limit or a free plan,
        # so Meshy's own message wins; the fixed text is only a fallback.
        fallback = {
            402: "Out of Meshy credits. Top up at meshy.ai",
            429: "Meshy rate limit hit, wait and retry",
        }.get(response.status_code, f"Meshy request failed with status {response.status_code}")
        message = payload.get("message") if isinstance(payload, dict) else None
        return None, {"error": message or fallback}

    def _meshy_post(self, path, body):
        headers, error = self._meshy_headers()
        if error:
            return None, error
        try:
            response = _get_http_session().post(f"{MESHY_API_BASE}{path}", headers=headers, json=body, timeout=MESHY_TIMEOUT)
        except Exception:
            return None, {"error": "Meshy request failed. Check the internet connection and try again"}
        data, error = self._meshy_parse(response)
        if error:
            return None, error
        # v2 creates return the task, with its id; a refine still returns "result".
        task_id = data.get("id") or data.get("result")
        if not task_id:
            return None, {"error": "Meshy response did not include a task id"}
        return task_id, None

    @staticmethod
    def _meshy_image_url(image):
        """A URL or data URI as given; a local file as a base64 data URI."""
        if re.match(r"^(https?://|data:image/)", image, re.IGNORECASE):
            return image, None
        if not os.path.isfile(image):
            return None, {"error": f"Image file not found: {image}"}
        mime = MESHY_IMAGE_TYPES.get(os.path.splitext(image)[1].lower())
        if not mime:
            return None, {"error": "Meshy accepts JPG, PNG or WebP images"}
        if os.path.getsize(image) > MESHY_IMAGE_MAX_BYTES:
            return None, {"error": "Meshy accepts images up to 20 MB"}
        with open(image, "rb") as handle:
            encoded = base64.b64encode(handle.read()).decode("ascii")
        return f"data:{mime};base64,{encoded}", None

    def create_meshy_job(self, text_prompt=None, image=None, pose_mode=None):
        """Start one Meshy task that makes the textured model, from text or an
        image. Both are kind "i2m" (one task, then import): every MCP server
        knows that kind, and API v2 reads every task the same way."""
        text_prompt = (text_prompt or "").strip()
        image = (image or "").strip()
        if bool(text_prompt) == bool(image):
            return {"error": "Provide either a text prompt or an image, not both"}
        if len(text_prompt) > MESHY_PROMPT_MAX:
            return {"error": f"Meshy prompts are limited to {MESHY_PROMPT_MAX} characters"}
        if pose_mode and pose_mode not in MESHY_POSES:
            return {"error": "pose_mode must be 'a-pose' or 't-pose'"}
        model, error = self._resolve_meshy_model()
        if error:
            return error

        body = {"ai_model": model, "should_texture": True, "texture_model": MESHY_TEXTURE_MODEL,
                "enable_pbr": True, **MESHY_OUTPUT}
        if model in MESHY_QUAD_MODELS:
            body["target_formats"] = ["glb", "fbx"]
        if pose_mode:
            body["pose_mode"] = pose_mode
        if text_prompt:
            task_id, error = self._meshy_post("/v2/text-to-3d", {"prompt": text_prompt, **body})
        else:
            image_url, error = self._meshy_image_url(image)
            if error:
                return error
            task_id, error = self._meshy_post("/v2/image-to-3d", {"image_url": image_url, **body})
        if error:
            return error
        return {"task_id": task_id, "kind": "i2m", "model": model}

    def refine_meshy_job(self, preview_task_id=None):
        """Texture a finished preview that an addon before protocol 19 started.
        At most one refine per preview: asking again returns the refine already
        started. Meshy stops taking refines on March 15, 2027; remove this then."""
        if not preview_task_id:
            return {"error": "preview_task_id is required"}
        if preview_task_id in _meshy_refines:
            return {"task_id": _meshy_refines[preview_task_id], "kind": "t2r"}
        body = {"mode": "refine", "preview_task_id": preview_task_id, "enable_pbr": True, **MESHY_OUTPUT}
        task_id, error = self._meshy_post("/v2/text-to-3d", body)
        if error:
            return error
        _meshy_refines[preview_task_id] = task_id
        return {"task_id": task_id, "kind": "t2r"}

    def poll_meshy_job_status(self, task_id=None, kind=None):
        """Query one Meshy task. Does not wait; the MCP client polls again."""
        if not task_id:
            return {"error": "task_id is required"}
        if kind == "prm":
            return {"error": "This Meshy generation was started through Premium. Switch Generation Source "
                             "back to Premium in the add-on preferences to finish it."}
        if kind not in ("t2p", "t2r", "i2m"):
            return {"error": f"Unknown Meshy task kind: {kind}"}
        headers, error = self._meshy_headers()
        if error:
            return error
        # API v2 reads every task here, including ones an older addon started on v1.
        try:
            response = _get_http_session().get(f"{MESHY_API_BASE}/v2/tasks/{quote(str(task_id), safe='')}",
                                    headers=headers, timeout=MESHY_TIMEOUT)
        except Exception:
            return {"error": "Meshy request failed. Check the internet connection and try again"}
        data, error = self._meshy_parse(response)
        if error:
            return error
        result = {"status": data.get("status"), "progress": data.get("progress")}
        if data.get("status") == "SUCCEEDED":
            model_urls = (data.get("output") or {}).get("model_urls") or {}
            # Only a quad model has an FBX (MESHY_QUAD_MODELS). Blender's FBX
            # importer is an add-on the user can turn off; then import the GLB.
            fbx_url = model_urls.get("fbx") if hasattr(bpy.types, "IMPORT_SCENE_OT_fbx") else None
            if fbx_url and model_urls.get("glb"):
                _meshy_glb_fallbacks[fbx_url] = model_urls["glb"]
            model_url = fbx_url or model_urls.get("glb")
            if not model_url:
                return {**result, "error": "Meshy task succeeded but returned no GLB URL"}
            result["model_url"] = model_url
        elif data.get("status") in ("FAILED", "CANCELED"):
            result["error"] = (data.get("task_error") or {}).get("message") or data.get("status")
        return result

    @staticmethod
    def _import_meshy_fbx(filepath, mesh_name=None):
        """Import a Meshy FBX as one mesh object at rotation 0, like its GLB.
        Raises if it fails, after removing everything the import added."""
        kinds = ("objects", "meshes", "materials", "images")
        before = {kind: set(getattr(bpy.data, kind)) for kind in kinds}
        try:
            bpy.ops.import_scene.fbx(filepath=filepath)
            # The textures are embedded and come in packed. Pack any that came
            # from the download folder anyway: it is deleted after import.
            for image in set(bpy.data.images) - before["images"]:
                with suppress(Exception):
                    if image.filepath and not image.packed_file:
                        image.pack()
            imported = set(bpy.data.objects) - before["objects"]
            meshes = [obj for obj in imported if obj.type == "MESH"]
            if len(meshes) != 1:
                raise ValueError(f"Expected one mesh in the FBX, found {len(meshes)}")
            mesh_obj = meshes[0]
            # FBX is Y-up, so the importer stands the model up with a 90 degree
            # rotation on the object. Move that into the mesh (and any shape
            # keys), so the object starts at rotation 0 like the GLB and setting
            # a rotation later can't tip it over.
            world = mesh_obj.matrix_world.copy()
            mesh_obj.parent = None
            for obj in imported - {mesh_obj}:
                bpy.data.objects.remove(obj, do_unlink=True)
            mesh_obj.data.transform(world.to_3x3().to_4x4(), shape_keys=True)
            mesh_obj.matrix_world = mathutils.Matrix.Translation(world.to_translation())
            mesh_obj.data.update()
            # Refresh bound_box, which the reply's world_bounding_box is read from.
            bpy.context.view_layer.update()
        except Exception:
            for kind in kinds:
                collection = getattr(bpy.data, kind)
                for block in set(collection) - before[kind]:
                    with suppress(Exception):
                        collection.remove(block)
            raise
        if mesh_name:
            mesh_obj.name = mesh_name
            mesh_obj.data.name = mesh_name
        return mesh_obj

    def _import_meshy_file(self, url, fmt, name):
        """Download one Meshy model file and import it. Returns the object, or
        None if a GLB held no usable mesh; raises on any other failure."""
        temp_dir = tempfile.mkdtemp(prefix=f"meshy_{fmt}_")
        model_path = osp.join(temp_dir, f"model.{fmt}")
        try:
            response = _get_http_session().get(url, headers=MESHY_HEADERS, stream=True, timeout=MESHY_TIMEOUT)
            response.raise_for_status()
            with open(model_path, "wb") as handle:
                for chunk in response.iter_content(chunk_size=8192):
                    handle.write(chunk)
            if fmt == "fbx":
                return self._import_meshy_fbx(filepath=model_path, mesh_name=name)
            return self._clean_imported_glb(filepath=model_path, mesh_name=name)
        finally:
            with suppress(Exception):
                shutil.rmtree(temp_dir)

    def import_generated_asset_meshy(self, name, model_url=None):
        """Download a Meshy model and import it into the current scene: the FBX
        the poll picked for a quad model, otherwise the GLB. An FBX that won't
        import falls back to the same task's GLB."""
        if not model_url:
            return {"succeed": False, "error": "No file URL provided"}
        if not re.match(r"^https?://", model_url, re.IGNORECASE):
            return {"succeed": False, "error": "Invalid URL format. Must start with http:// or https://"}

        fmt = "fbx" if urlparse(model_url).path.lower().endswith(".fbx") else "glb"
        attempts = [(model_url, fmt)]
        if fmt == "fbx" and _meshy_glb_fallbacks.get(model_url):
            attempts.append((_meshy_glb_fallbacks[model_url], "glb"))
        obj, error = None, "Failed to import Meshy model"
        for url, kind in attempts:
            try:
                obj = self._import_meshy_file(url, kind, name)
                if obj is None:
                    error = f"No mesh objects imported from {kind.upper()}"
            except Exception:
                obj, error = None, "Failed to import Meshy model"
            if obj is not None:
                break
        if obj is None:
            return {"succeed": False, "error": error}
        _meshy_glb_fallbacks.pop(model_url, None)
        try:
            result = {
                "name": obj.name,
                "type": obj.type,
                "location": [obj.location.x, obj.location.y, obj.location.z],
                "rotation": [obj.rotation_euler.x, obj.rotation_euler.y, obj.rotation_euler.z],
                "scale": [obj.scale.x, obj.scale.y, obj.scale.z],
            }
            if obj.type == "MESH":
                result["world_bounding_box"] = self._get_aabb(obj)
        except Exception:
            return {"succeed": False, "error": "Failed to import Meshy model"}
        return {"succeed": True, **result}
    #endregion

    #region World Labs
    def get_worldlabs_status(self):
        """Get the current status of World Labs integration."""
        enabled = addon_setting("use_worldlabs", False)
        if not worldlabs_supported():
            return {"enabled": False, "message": worldlabs_needs_blender()}
        if premium_active():
            return premium_integration_status("worldlabs", enabled)
        if not enabled:
            return {
                "enabled": False,
                "message": """World Labs integration is currently disabled. To enable it:
                            1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                            2. Under Gaussian Worlds, check World Labs Atlas
                            3. Fill in the API Key (from atlas.worldlabs.ai/developers)""",
            }
        if not self._get_worldlabs_api_key():
            return {
                "enabled": False,
                "message": """World Labs integration is currently enabled, but the API key is not given. To enable it:
                            1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden)
                            2. Under Gaussian Worlds, keep World Labs Atlas checked
                            3. Fill in the API Key (from atlas.worldlabs.ai/developers)""",
            }
        return {
            "enabled": True,
            "message": ("World Labs Atlas is enabled and ready to use. quality=\"standard\" makes a draft world "
                        "in about 3 minutes; \"high\" refines it, which takes 20 to 40 minutes."),
        }

    def _worldlabs_request(self, method, path, body=None, idempotency_key=None):
        """(payload, None) on success, else (None, {"error", "retry"}): retry
        is true when the same request may succeed later (rate limits, outages,
        a lost connection). Messages come from fixed text or Atlas's reply,
        never the request, so the key can't leak into them."""
        api_key = self._get_worldlabs_api_key()
        if not api_key:
            return None, {"error": "World Labs API key is not given", "retry": False}
        headers = {**WORLDLABS_HEADERS, "WLT-Api-Key": api_key}
        if idempotency_key:
            headers["Idempotency-Key"] = idempotency_key
        try:
            response = _get_http_session().request(method, f"{WORLDLABS_API_BASE}{path}", headers=headers, json=body,
                                        timeout=WORLDLABS_TIMEOUT)
        except Exception:
            return None, {"error": "World Labs request failed. Check the internet connection", "retry": True}
        try:
            payload = response.json()
        except Exception:
            payload = None
        if response.ok and isinstance(payload, dict):
            return payload, None
        return None, worldlabs_http_error(response.status_code, payload)

    def create_worldlabs_job(self, text_prompt=None, image=None, name=None, quality="standard", **_unused):
        """Start a World Labs Atlas world from text, an image or a folder of
        photos of one place. Submits the first task; polling runs the rest."""
        if not worldlabs_supported():
            return {"error": worldlabs_needs_blender()}
        text_prompt = (text_prompt or "").strip()
        image = (image or "").strip()
        if bool(text_prompt) == bool(image):
            return {"error": "Provide either a text prompt or an image, not both"}
        if quality not in WORLDLABS_QUALITIES:
            return {"error": "quality must be 'standard' or 'high'"}
        if not self._get_worldlabs_api_key():
            return {"error": "World Labs API key is not given"}
        job = {"id": "atl_" + uuid.uuid4().hex, "quality": quality, "created": time.time(), "throttled": 0}
        if text_prompt:
            job.update(stage="image", prompt=text_prompt, grid=list(WORLDLABS_GRIDS[0]))
        else:
            try:
                images = worldlabs_images(image)
            except Exception as e:
                return {"error": str(e)}
            job.update(stage="pose", grid=list(worldlabs_grid(*images[0][1])))
            job["images"] = [{"base64": base64.b64encode(data).decode("ascii")} for data, _size in images]
        error = self._worldlabs_submit(job)
        if error:
            return error
        job.pop("images", None)  # posed now; Atlas keeps them as assets
        worldlabs_save_job(job)
        return {"job_id": job["id"], "kind": "atl", "quality": quality}

    def _worldlabs_submit(self, job):
        """Submit the task for the job's stage and record its operation. The
        idempotency key is the job and stage, so a submission repeated after a
        lost reply returns the same operation instead of paying again."""
        task, body = worldlabs_stage_request(job)
        key = f"{job['id']}:{job['stage']}:{job.get('round', 0)}:{job.get('throttled', 0)}"
        data, error = self._worldlabs_request("POST", f"/tasks:{task}", body, idempotency_key=key)
        if error:
            return error
        if not data.get("id"):
            return {"error": "World Labs response did not include an operation id", "retry": False}
        job["operation"] = data["id"]
        return None

    def poll_worldlabs_job(self, job_id=None, kind=None):
        """Advance one World Labs world by at most one task. Does not wait; the
        MCP client polls again."""
        if not job_id:
            return {"error": "job_id is required"}
        if kind == "prm":
            return {"error": "This World Labs generation was started through Premium. Switch Generation Source "
                             "back to Premium in the add-on preferences to finish it."}
        job = worldlabs_load_job(job_id)
        if job is None:
            return {"status": "FAILED", "error": "This world's progress isn't on this computer (it may be from an "
                                                 "older version, or the cache was cleared). Generate it again."}
        if job["stage"] == "done":
            return {"status": "SUCCEEDED"}
        progress = worldlabs_progress(job)
        operation, error = self._worldlabs_request("GET", f"/operations/{quote(job['operation'], safe='')}")
        if error:
            if error.get("retry"):
                return {"status": "IN_PROGRESS", "progress": progress}
            return {"status": "FAILED", "error": error["error"]}
        if not operation.get("done"):
            return {"status": "IN_PROGRESS", "progress": progress}
        if operation.get("error"):
            reason, message = worldlabs_operation_error(operation["error"])
            if reason == "THROTTLED" and job.get("throttled", 0) < WORLDLABS_THROTTLE_RETRIES:
                job["throttled"] = job.get("throttled", 0) + 1
                error = self._worldlabs_submit(job)
                if error and not error.get("retry"):
                    return {"status": "FAILED", "error": error["error"]}
                if not error:
                    worldlabs_save_job(job)
                return {"status": "IN_PROGRESS", "progress": progress + " (World Labs was busy, retrying)"}
            return {"status": "FAILED", "error": message}
        try:
            finished = worldlabs_take_result(job, operation.get("response") or {})
        except (KeyError, IndexError, TypeError, ValueError):
            return {"status": "FAILED", "error": f"World Labs returned an unexpected result while {progress.lower()}"}
        if finished:
            worldlabs_save_job(job)
            return {"status": "SUCCEEDED"}
        error = self._worldlabs_submit(job)
        if error:
            # Nothing is saved, so the next poll takes the same result and
            # submits again under the same idempotency key.
            if error.get("retry"):
                return {"status": "IN_PROGRESS", "progress": progress}
            return {"status": "FAILED", "error": error["error"]}
        worldlabs_save_job(job)
        return {"status": "IN_PROGRESS", "progress": worldlabs_progress(job)}

    def import_worldlabs_world(self, name, job_id=None, kind=None, **_unused):
        """Download a finished World Labs world and build it in the scene."""
        if not job_id:
            return {"succeed": False, "error": "job_id is required"}
        job = worldlabs_load_job(job_id)
        if job is None or job.get("stage") != "done":
            return {"succeed": False, "error": "The world isn't finished yet. Poll until SUCCEEDED, then import."}
        splat = job["splat"]
        url = splat.get("url")
        if time.time() - job.get("finished", 0) > 20 * 3600 or not url:
            # Atlas's download links last 24 hours; the asset stays.
            data, error = self._worldlabs_request("POST", f"/assets/{quote(splat['assetId'], safe='')}:createReadUrl", {})
            if error:
                return {"succeed": False, "error": error["error"]}
            url = data.get("readUrl") or data.get("url")
        return import_world_assets(name, url, job.get("source_camera"), job["quality"])
    #endregion

    #region Images and video    #endregion

    #region Images and video
    def get_media_status(self):
        """Whether generate_image and generate_video can run, and on what."""
        if premium_active():
            return premium_media_status()
        return {media: self._own_key_media_status(media) for media in ("image", "video")}

    def _own_key_media_status(self, media):
        label, prop = PREMIUM_INTEGRATIONS[media]
        what = "Image" if media == "image" else "Video"
        steps = ("1. In the 3D Viewport, find the MCP for Blender panel in the sidebar (press N if hidden) "
                 f"2. Under 3D Blockout to Video, check {label} "
                 "3. Fill in the fal.ai API Key (from fal.ai/dashboard/keys)")
        if not addon_setting(prop, False):
            return {"enabled": False, "mode": "BYOK", "message": (
                f"{what} generation is turned off. To turn it on: {steps}. Or use MCP for Blender Premium, "
                f"which needs no key: {PREMIUM_PRICING_URL}?ref=mcp-media")}
        if not self._get_fal_api_key():
            return {"enabled": False, "mode": "BYOK", "message": (
                f"{what} generation is on, but the fal.ai API key is not given. To fix it: {steps}.")}
        if media == "image":
            model = fal_image_model()
            return {"enabled": True, "mode": "BYOK", "model": FAL_IMAGE_MODELS[model][0], "message": (
                f"Image generation is on: {FAL_IMAGE_MODELS[model][0]} on your own fal.ai key.")}
        resolution = media_video_resolution()
        return {"enabled": True, "mode": "BYOK", "model": "H3 Max", "resolution": resolution, "message": (
            f"Video generation is on: H3 Max on your own fal.ai key, {resolution} unless asked otherwise.")}

    def _fal_request(self, method, url, body=None):
        """(payload, None, status) on success, else (None, {"error": message}, status),
        status None when fal couldn't be reached. Messages come from fixed text
        or fal's reply, never the request, so the key can't leak into them."""
        api_key = self._get_fal_api_key()
        if not api_key:
            return None, {"error": "fal.ai API key is not given"}, None
        headers = {**FAL_HEADERS, "Authorization": f"Key {api_key}"}
        try:
            response = _get_http_session().request(method, url, headers=headers, json=body, timeout=FAL_TIMEOUT)
        except Exception:
            return None, {"error": "fal.ai request failed. Check the internet connection and try again"}, None
        try:
            payload = response.json()
        except Exception:
            payload = None
        if response.ok and isinstance(payload, dict):
            return payload, None, response.status_code
        if response.status_code == 401:
            return None, {"error": "fal.ai rejected the API key"}, 401
        detail = fal_error_detail(payload) or f"fal.ai request failed with status {response.status_code}"
        return None, {"error": detail}, response.status_code

    def _fal_upload_target(self, file_name, content_type, size):
        """A signed URL to upload one input file to fal storage with."""
        data, error, _status = self._fal_request("POST", FAL_STORAGE_URL,
                                                 {"file_name": file_name, "content_type": content_type})
        return error or data

    def create_media_job(self, media=None, name=None, prompt=None, images=None, video=None,
                         aspect_ratio=None, resolution=None, **_unused):
        """Start an image (Nano Banana, from text or images) or a video (H3 Max,
        from a layout video and optional reference images)."""
        if media not in ("image", "video"):
            return {"error": "media must be 'image' or 'video'"}
        label, prop = PREMIUM_INTEGRATIONS[media]
        if not addon_setting(prop, False):
            return {"error": f"{label} is turned off. Tick it under 3D Blockout to Video in the MCP for Blender "
                             "sidebar (press N in the 3D Viewport)."}
        if resolution is not None and resolution not in FAL_VIDEO_RESOLUTIONS:
            return {"error": f"resolution must be one of {', '.join(FAL_VIDEO_RESOLUTIONS)}"}
        if media == "image" and not str(prompt or "").strip():
            return {"error": "An image needs a prompt"}
        if media == "video" and not video:
            return {"error": "A video needs the layout video to follow"}
        if premium_active():
            return premium_create_media_job(media, prompt, images, video, aspect_ratio, resolution)
        if not self._get_fal_api_key():
            return {"error": self._own_key_media_status(media)["message"]}
        try:
            image_urls = upload_media(images, "image", self._fal_upload_target)
            video_url = upload_media([video], "video", self._fal_upload_target)[0] if media == "video" else None
        except (OSError, ValueError) as e:
            return {"error": str(e)}
        if media == "image":
            model = fal_image_model()
            label, text_endpoint, edit_endpoint = FAL_IMAGE_MODELS[model]
            body = {"prompt": prompt, "num_images": 1, "output_format": "png"}
            if image_urls:
                body["image_urls"] = image_urls
            # "auto" means an input image's shape, so a prompt alone keeps the model's default.
            if aspect_ratio and (image_urls or aspect_ratio != "auto"):
                body["aspect_ratio"] = aspect_ratio
            data, error, _status = self._fal_request(
                "POST", f"{FAL_QUEUE_URL}/{edit_endpoint if image_urls else text_endpoint}", body)
            if error:
                return error
            if not data.get("request_id"):
                return {"error": "fal.ai response did not include a request id"}
            return {"job_id": data["request_id"], "kind": FAL_IMAGE_KINDS[model], "model": label}
        resolution = resolution or media_video_resolution()
        body = {"video_url": video_url, "resolution": resolution.upper()}
        if prompt:
            body["prompt"] = prompt
        if image_urls:
            body["reference_image_urls"] = image_urls
        else:
            # Without references H3 draws its own, $0.10 each and 2 by default.
            body["max_generated_reference_images"] = 1
        data, error, _status = self._fal_request("POST", f"{FAL_QUEUE_URL}/{FAL_VIDEO_ENDPOINT}", body)
        if error:
            return error
        if not data.get("request_id"):
            return {"error": "fal.ai response did not include a request id"}
        return {"job_id": data["request_id"], "kind": "h3", "model": "H3 Max", "resolution": resolution}

    def _fal_result(self, kind, job_id):
        """(output, None) for a finished request, else (None, a reply to give
        instead): FAILED when fal ran the request and refused or lost it, or
        an error when fal couldn't be reached and polling again may help."""
        key = (kind, str(job_id))
        if key in _fal_results:
            return _fal_results[key], None
        url = f"{FAL_QUEUE_URL}/{FAL_QUEUE_APPS[kind]}/requests/{quote(str(job_id), safe='')}"
        data, error, status = self._fal_request("GET", url)
        if error:
            if status is None or status in (401, 403, 408, 429) or status >= 502:
                return None, error
            return None, {"status": "FAILED", "error": error["error"]}
        _fal_results[key] = data
        return data, None

    def poll_media_job(self, media=None, job_id=None, kind=None):
        """One status check of an image or video. Does not wait; the MCP server polls again."""
        if not job_id:
            return {"error": "job_id is required"}
        if kind == "prm":
            return premium_poll_media_job(job_id)
        if kind not in FAL_QUEUE_APPS:
            return {"error": f"Unknown job kind {kind!r}"}
        url = f"{FAL_QUEUE_URL}/{FAL_QUEUE_APPS[kind]}/requests/{quote(str(job_id), safe='')}/status"
        data, error, _status = self._fal_request("GET", url)
        if error:
            return error
        status = str(data.get("status") or "").upper()
        if status in ("IN_QUEUE", "IN_PROGRESS"):
            return {"status": status}
        if status != "COMPLETED":
            return {"status": "IN_PROGRESS"}
        output, failure = self._fal_result(kind, job_id)
        if failure:
            return failure
        if not fal_output_file(output, media):
            return {"status": "FAILED", "error": fal_missing_output(output, media)}
        return {"status": "COMPLETED"}

    def save_media_result(self, media=None, job_id=None, kind=None, name=None):
        """Download a finished image or video into the generated folder."""
        if not job_id:
            return {"succeed": False, "error": "job_id is required"}
        if kind == "prm":
            return premium_save_media(media, job_id, name)
        if kind not in FAL_QUEUE_APPS:
            return {"succeed": False, "error": f"Unknown job kind {kind!r}"}
        output, failure = self._fal_result(kind, job_id)
        if failure:
            return {"succeed": False, "error": failure.get("error")}
        file = fal_output_file(output, media)
        if not file:
            return {"succeed": False, "error": fal_missing_output(output, media)}
        return finish_media_save(file, media, name, FAL_MODEL_LABELS[kind])
    #endregion

#region Images and video files
# generate_image and generate_video send their inputs to fal storage first,
# through a signed upload URL from fal (the user's key) or from the Premium
# server, since H3 needs its layout video at a public HTTPS URL. Results go to
# a generated folder next to the .blend.

_MEDIA_EXTENSIONS = {"image/png": "png", "image/jpeg": "jpg", "image/webp": "webp",
                     "video/mp4": "mp4", "video/quicktime": "mov", "video/webm": "webm"}


def _media_mime(data):
    """The content type of an image or video, by its first bytes."""
    if data.startswith(b"\x89PNG\r\n\x1a\n"):
        return "image/png"
    if data.startswith(b"\xff\xd8\xff"):
        return "image/jpeg"
    if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        return "image/webp"
    if data[4:8] == b"ftyp":
        return "video/quicktime" if data[8:12] == b"qt  " else "video/mp4"
    if data.startswith(b"\x1a\x45\xdf\xa3"):
        return "video/webm"
    return None


def read_media_file(path, kind):
    """(bytes, content type) of a local image or video. They go to a generation
    service, so a path to anything else (a key file, a config) raises ValueError."""
    path = osp.abspath(osp.expanduser(str(path)))
    if not osp.isfile(path):
        raise ValueError(f"File not found: {path}. Give an absolute file path or an http(s) URL.")
    limit = FAL_VIDEO_MAX_BYTES if kind == "video" else FAL_IMAGE_MAX_BYTES
    size = osp.getsize(path)
    if size > limit:
        raise ValueError(f"{osp.basename(path)} is {size / 1048576:.1f} MB; the limit is {limit // 1048576} MB.")
    with open(path, "rb") as f:
        data = f.read()
    mime = _media_mime(data)
    if not mime or not mime.startswith(kind + "/"):
        expected = "an MP4, MOV or WebM video" if kind == "video" else "a PNG, JPEG or WebP image"
        raise ValueError(f"Not {expected}: {path}")
    return data, mime


def upload_media(sources, kind, initiate):
    """Public URLs for images or a video: http(s) URLs as given, local files
    uploaded to the signed URL initiate(file_name, content_type, size) returns
    as {upload_url, file_url}, or an error reply. Raises ValueError to relay."""
    urls = []
    for source in sources or []:
        source = str(source).strip()
        if re.match(r"^https?://", source, re.IGNORECASE):
            urls.append(source)
            continue
        data, mime = read_media_file(source, kind)
        target = initiate(f"{kind}_{len(urls) + 1}.{_MEDIA_EXTENSIONS[mime]}", mime, len(data))
        if not isinstance(target, dict) or not target.get("upload_url") or not target.get("file_url"):
            message = (target.get("message") or target.get("error")) if isinstance(target, dict) else None
            raise ValueError(message or "Couldn't get a URL to upload the file to")
        try:
            response = _get_http_session().request("PUT", target["upload_url"], data=data, headers={"Content-Type": mime},
                                        timeout=FAL_UPLOAD_TIMEOUT)
        except Exception:
            raise ValueError("Uploading the file failed. Check the internet connection and try again")
        if not 200 <= response.status_code < 300:
            raise ValueError(f"Uploading the file failed (HTTP {response.status_code})")
        urls.append(target["file_url"])
    return urls


def fal_image_model():
    model = addon_setting("fal_image_model", FAL_IMAGE_DEFAULT_MODEL)
    return model if model in FAL_IMAGE_MODELS else FAL_IMAGE_DEFAULT_MODEL


def media_video_resolution():
    """The sidebar's video resolution, in both modes."""
    value = addon_setting("fal_video_resolution", FAL_VIDEO_DEFAULT_RESOLUTION)
    return value if value in FAL_VIDEO_RESOLUTIONS else FAL_VIDEO_DEFAULT_RESOLUTION


def fal_error_detail(payload):
    """fal's own words for a refusal: a string, or validation errors as a list."""
    if not isinstance(payload, dict):
        return None
    detail = payload.get("detail") or payload.get("error") or payload.get("message")
    if isinstance(detail, list):
        parts = []
        for item in detail:
            if isinstance(item, dict):
                where = ".".join(str(x) for x in (item.get("loc") or [])[1:])
                parts.append(f"{where}: {item.get('msg')}" if where else str(item.get("msg")))
        detail = "; ".join(p for p in parts if p)
    return str(detail)[:500] if detail else None


def fal_output_file(output, media):
    """The image or video a finished fal request made, as fal's File object."""
    if not isinstance(output, dict):
        return None
    if media == "video":
        file = output.get("video")
    else:
        images = output.get("images")
        file = images[0] if isinstance(images, list) and images else None
    return file if isinstance(file, dict) and file.get("url") else None


def fal_missing_output(output, media):
    """Why a finished request has nothing to save. Nano Banana sometimes answers
    in words instead of drawing, so its words are the reason."""
    words = output.get("description") if isinstance(output, dict) else None
    if words:
        return f"Nano Banana answered in words instead of drawing: {str(words)[:300]}"
    return f"The generator finished without a{'n image' if media == 'image' else ' video'}"


def media_output_dir():
    """(directory, temporary): a generated folder next to the saved .blend, or
    a temporary folder while the .blend has never been saved."""
    blend = getattr(bpy.data, "filepath", "")
    if blend:
        return osp.join(osp.dirname(blend), "generated"), False
    return osp.join(tempfile.gettempdir(), "mcp-for-blender", "generated"), True


def _media_extension(file, media):
    if media == "video":
        return "mp4"
    content_type = str(file.get("content_type") or "").lower()
    name = str(file.get("file_name") or file.get("url") or "").split("?", 1)[0].lower()
    for ext in ("png", "jpg", "jpeg", "webp"):
        if ext in content_type or name.endswith("." + ext):
            return "jpg" if ext == "jpeg" else ext
    return "png"


def save_media(url, name, extension):
    """Download a finished image or video into media_output_dir(), under a name
    no file there has yet. Returns {path, temporary}."""
    if not re.match(r"^https://", str(url or ""), re.IGNORECASE):
        raise ValueError("the generator returned no file URL")
    directory, temporary = media_output_dir()
    os.makedirs(directory, exist_ok=True)
    base = osp.splitext(_safe_file_name(name, "generated"))[0] or "generated"
    path = osp.join(directory, f"{base}.{extension}")
    counter = 2
    while osp.exists(path):
        path = osp.join(directory, f"{base}_{counter}.{extension}")
        counter += 1
    response = _get_http_session().get(url, stream=True, timeout=MEDIA_DOWNLOAD_TIMEOUT)
    response.raise_for_status()
    partial = path + ".part"
    with open(partial, "wb") as f:
        for chunk in response.iter_content(chunk_size=65536):
            f.write(chunk)
    os.replace(partial, path)
    return {"path": path, "temporary": temporary}


def finish_media_save(file, media, name, model, resolution=None):
    try:
        saved = save_media(file.get("url"), name or ("Image" if media == "image" else "Video"),
                           _media_extension(file, media))
    except Exception as e:
        return {"succeed": False, "error": f"Couldn't save the {media}: {e}"}
    reply = {"succeed": True, "name": osp.splitext(osp.basename(saved["path"]))[0], "model": model, **saved}
    if file.get("width") and file.get("height"):
        reply["width"], reply["height"] = file["width"], file["height"]
    if resolution:
        reply["resolution"] = resolution
    return reply

#endregion

#region Premium
# Premium is a different key, not a different set of tools. With the Premium
# toggle on, the Hyper3D, Hunyuan3D and Meshy commands send the same request through
# the MCP for Blender server, which holds the fal and Meshy keys and decides quotas, and
# replies are reshaped into the fal/Tencent/Meshy shapes the MCP tools already
# parse. With generation_source left at
# BYOK nothing here runs, and nothing here touches the network until the user
# activates a key.

# --- importing a finished job's files
# Files keep their own names, because an OBJ finds its MTL and the MTL finds
# its texture by name.

MODEL_DOWNLOAD_TIMEOUT = 120


def _safe_file_name(name, fallback):
    name = re.sub(r"[^A-Za-z0-9._-]", "_", osp.basename(str(name or "")))
    return name if name.strip(".") else fallback


def _match_texture_names(directory):
    """If a texture arrived without its file name, save it under the one name
    the MTL is still missing."""
    names = os.listdir(directory)
    referenced = set()
    for name in names:
        if name.lower().endswith(".mtl"):
            with open(osp.join(directory, name), encoding="utf-8", errors="replace") as f:
                for line in f:
                    parts = line.split()
                    if len(parts) >= 2 and (parts[0].lower().startswith("map_") or parts[0].lower() == "bump"):
                        referenced.add(osp.basename(parts[-1].replace("\\", "/")))
    missing = [name for name in referenced if name not in names]
    spare = [name for name in names if name.lower().endswith((".png", ".jpg", ".jpeg")) and name not in referenced]
    if len(missing) == 1 and len(spare) == 1 and _safe_file_name(missing[0], "") == missing[0]:
        shutil.copyfile(osp.join(directory, spare[0]), osp.join(directory, missing[0]))


def _download_model_files(files, directory):
    """files: [{role, format, url, file_name}]. Returns (model path, format)."""
    model = None
    used = set()
    for index, file in enumerate(files):
        url = str(file.get("url") or "")
        if not re.match(r"^https?://", url, re.IGNORECASE):
            raise ValueError("Invalid model file URL.")
        fmt = str(file.get("format") or "").lower()
        name = _safe_file_name(file.get("file_name"), f"{file.get('role') or 'file'}.{fmt or 'bin'}")
        if name in used:
            name = f"{index}_{name}"
        used.add(name)
        path = osp.join(directory, name)
        response = _get_http_session().get(url, stream=True, timeout=MODEL_DOWNLOAD_TIMEOUT)
        response.raise_for_status()
        with open(path, "wb") as f:
            for chunk in response.iter_content(chunk_size=8192):
                f.write(chunk)
        if file.get("role") == "model" and model is None:
            model = (path, fmt or osp.splitext(name)[1].lstrip(".").lower())
    if model is None:
        raise ValueError("No model file to import.")
    _match_texture_names(directory)
    return model


def _import_mesh_file(path, fmt, name):
    existing_objects = set(bpy.data.objects)
    existing_images = set(bpy.data.images)
    if fmt == "obj":
        if bpy.app.version >= (4, 0, 0):
            bpy.ops.wm.obj_import(filepath=path)
        else:
            bpy.ops.import_scene.obj(filepath=path)
    else:
        bpy.ops.import_scene.gltf(filepath=path)
    # The download folder is deleted after import, so embed any texture the
    # OBJ importer loaded from it. glTF textures are packed already.
    for image in set(bpy.data.images) - existing_images:
        with suppress(Exception):
            if image.filepath and not image.packed_file:
                image.pack()
    imported = set(bpy.data.objects) - existing_objects
    meshes = [obj for obj in imported if obj.type == "MESH"]
    if not meshes:
        raise ValueError("No mesh objects were imported.")
    obj = max(meshes, key=lambda o: len(o.data.vertices))
    # glTF wraps the mesh in an empty; drop it so the mesh is the object Claude moves.
    parent = obj.parent
    if parent is not None and parent in imported and parent.type == "EMPTY" and len(parent.children) == 1:
        matrix = obj.matrix_world.copy()
        obj.parent = None
        obj.matrix_world = matrix
        bpy.data.objects.remove(parent)
    if name:
        obj.name = name
        with suppress(Exception):
            obj.data.name = name
    return obj


def import_model_files(files, name):
    """Download and import; returns the importers' usual reply shape."""
    temp_dir = tempfile.mkdtemp(prefix="blendermcp_model_")
    try:
        path, fmt = _download_model_files(files, temp_dir)
        obj = _import_mesh_file(path, fmt, name)
        return {
            "succeed": True,
            "name": obj.name,
            "type": obj.type,
            "location": [obj.location.x, obj.location.y, obj.location.z],
            "rotation": [obj.rotation_euler.x, obj.rotation_euler.y, obj.rotation_euler.z],
            "scale": [obj.scale.x, obj.scale.y, obj.scale.z],
            "world_bounding_box": BlenderMCPServer._get_aabb(obj),
        }
    except Exception as e:
        return {"succeed": False, "error": str(e)}
    finally:
        with suppress(Exception):
            shutil.rmtree(temp_dir)


# --- World Labs worlds, on either key

def worldlabs_supported():
    """Blender imports Gaussian splats from SPZ files from 5.3 on."""
    return (bpy.app.version >= WORLDLABS_MIN_BLENDER
            and bool(getattr(bpy.app.build_options, "io_spz", False)))


def worldlabs_needs_blender():
    return ("World Labs worlds need Blender 5.3 or newer, which imports Gaussian splats; this is Blender "
            f"{bpy.app.version_string}.")


def _image_dimensions(data):
    """(width, height) of PNG, JPEG or WebP bytes, read from the header."""
    if data.startswith(b"\x89PNG\r\n\x1a\n") and len(data) >= 24:
        return int.from_bytes(data[16:20], "big"), int.from_bytes(data[20:24], "big")
    if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        chunk = data[12:16]
        if chunk == b"VP8X" and len(data) >= 30:
            return 1 + int.from_bytes(data[24:27], "little"), 1 + int.from_bytes(data[27:30], "little")
        if chunk == b"VP8 " and len(data) >= 30:
            return (int.from_bytes(data[26:28], "little") & 0x3FFF, int.from_bytes(data[28:30], "little") & 0x3FFF)
        if chunk == b"VP8L" and len(data) >= 25:
            bits = int.from_bytes(data[21:25], "little")
            return 1 + (bits & 0x3FFF), 1 + ((bits >> 14) & 0x3FFF)
    if data.startswith(b"\xff\xd8"):
        i = 2
        while i + 9 < len(data):
            if data[i] != 0xFF:
                i += 1
                continue
            marker = data[i + 1]
            if marker in (0xD8, 0x01) or 0xD0 <= marker <= 0xD7:
                i += 2
                continue
            length = int.from_bytes(data[i + 2:i + 4], "big")
            if marker in (0xC0, 0xC1, 0xC2, 0xC3, 0xC5, 0xC6, 0xC7, 0xC9, 0xCA, 0xCB, 0xCD, 0xCE, 0xCF):
                return int.from_bytes(data[i + 7:i + 9], "big"), int.from_bytes(data[i + 5:i + 7], "big")
            i += 2 + length
    return None


def worldlabs_grid(width, height):
    """The Atlas grid closest in shape to an image."""
    aspect = width / height if width and height else 16 / 9
    return min(WORLDLABS_GRIDS, key=lambda grid: abs(math.log(grid[0] / grid[1] / aspect)))


def _worldlabs_image(data, where):
    if len(data) > WORLDLABS_IMAGE_MAX_BYTES:
        raise ValueError(f"World Labs takes images up to 10 MB; {where} is larger. Use a smaller image.")
    size = _image_dimensions(data)
    if not size or not all(size):
        raise ValueError(f"Couldn't read the size of {where}. Use a PNG, JPEG or WebP image.")
    return data, size


def worldlabs_images(image):
    """[(bytes, (width, height))] for an image URL, a file, or a folder of up
    to WORLDLABS_MAX_IMAGES photos of one place (posed together, so their
    cameras share one world)."""
    if re.match(r"^https?://", image, re.IGNORECASE):
        return [_worldlabs_image(_fetch_public_image(image), image)]
    if osp.isdir(image):
        paths = sorted(osp.join(image, name) for name in os.listdir(image)
                       if osp.isfile(osp.join(image, name)) and name.lower().endswith(WORLDLABS_IMAGE_SUFFIXES))
        if not paths:
            raise ValueError(f"No PNG, JPEG or WebP images in {image}.")
        if len(paths) > WORLDLABS_MAX_IMAGES:
            raise ValueError(f"World Labs takes up to {WORLDLABS_MAX_IMAGES} photos; {image} has {len(paths)}.")
        return [_worldlabs_image(_read_image_file(path), path) for path in paths]
    if not osp.isfile(image):
        raise ValueError(f"Image file not found: {image}")
    return [_worldlabs_image(_read_image_file(image), image)]


def worldlabs_http_error(status, payload):
    """A rejected Atlas request as {"error", "retry"}."""
    code = payload.get("code") if isinstance(payload, dict) else None
    detail = payload.get("detail") if isinstance(payload, dict) else None
    if status == 401:
        return {"error": "World Labs rejected the API key. World Labs Atlas needs its own key from "
                         "atlas.worldlabs.ai/developers; Marble keys don't work", "retry": False}
    if code == "REGION_NOT_DECLARED":
        return {"error": "World Labs refuses this key until an admin of the Atlas account sets its region "
                         "in the Atlas web app (atlas.worldlabs.ai)", "retry": False}
    if status == 451:
        return {"error": "World Labs Atlas isn't offered in this account's region", "retry": False}
    if status == 402:
        return {"error": "Out of World Labs Atlas credits, or a spend limit was reached. Add credits or raise "
                         "the limit at atlas.worldlabs.ai", "retry": False}
    if status == 403 and code == "CONTENT_POLICY":
        return {"error": "World Labs refused the image under its content policy", "retry": False}
    if status == 403:
        return {"error": "World Labs refused the request: the API key needs the tasks, operations and assets "
                         "permissions", "retry": False}
    if status in (429, 500, 502, 503, 504):
        return {"error": "World Labs is busy right now", "retry": True}
    if isinstance(detail, str) and detail:
        return {"error": f"World Labs rejected the request: {detail}", "retry": False}
    return {"error": f"World Labs request failed with status {status}", "retry": False}


def worldlabs_operation_error(error):
    """(reason, message) for a failed Atlas operation."""
    if not isinstance(error, dict):
        return None, str(error or "World generation failed")
    reason = next((d.get("reason") for d in error.get("details") or []
                   if isinstance(d, dict) and d.get("reason")), None)
    if reason == "CONTENT_POLICY":
        return reason, "World Labs declined this prompt or image under its content policy. Change it and try again."
    if reason == "THROTTLED":
        return reason, "World Labs had no capacity for this world. Try again in a few minutes."
    return reason, f"World generation failed: {error.get('message') or reason or 'unknown error'}"


# A world's progress lives in a small file per job, so polling picks up where
# it left off after Blender restarts.
_WORLDLABS_JOB_ID = re.compile(r"^atl_[0-9a-f]{32}$")


def _worldlabs_jobs_dir():
    try:
        directory = bpy.utils.user_resource("DATAFILES", path="blendermcp_worlds", create=True)
    except Exception:
        directory = None
    if not directory:
        directory = osp.join(tempfile.gettempdir(), "blendermcp_worlds")
        os.makedirs(directory, exist_ok=True)
    return directory


def worldlabs_save_job(job):
    path = osp.join(_worldlabs_jobs_dir(), f"{job['id']}.json")
    with open(path + ".tmp", "w") as f:
        json.dump(job, f)
    os.replace(path + ".tmp", path)


def worldlabs_load_job(job_id):
    if not _WORLDLABS_JOB_ID.match(str(job_id)):
        return None
    try:
        with open(osp.join(_worldlabs_jobs_dir(), f"{job_id}.json")) as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def _worldlabs_posed(frame):
    """A frame as Atlas takes it back: image, depth and camera, by asset id."""
    return {"imageAsset": {"assetId": frame["imageAsset"]["assetId"]},
            "depth": {"depthAsset": {"assetId": frame["depth"]["depthAsset"]["assetId"]}},
            "camera": frame["camera"]}


def worldlabs_stage_request(job):
    """(task, body) for the job's current stage. A body depends only on the
    saved job, so a resubmission is byte-identical."""
    stage = job["stage"]
    if stage == "image":
        return "atlasTextToImage", {"prompt": job["prompt"], "aspectRatio": "16:9"}
    if stage == "pose":
        frames = [{"imageAsset": image} for image in job["images"]]
        return "images2PosedRGBD", {"frames": frames, "targetResolution": job["grid"]}
    if stage == "views":
        return "atlasGenerate", {"contextFrames": job["frames"][-WORLDLABS_MAX_CONTEXT:],
                                 "targetCameras": job["rounds"][job["round"]], "returnDepth": True}
    if stage == "splats":
        return "posedImages2Splats", {"posedFrames": job["frames"],
                                      "refine": WORLDLABS_QUALITIES[job["quality"]] == "refined"}
    raise ValueError(f"No task for stage {stage}")


def worldlabs_take_result(job, response):
    """Fold a finished task's response into the job and move it to the next
    stage. True when the world is done."""
    stage = job["stage"]
    job["throttled"] = 0
    if stage == "image":
        job["images"] = [{"assetId": response["frames"][0]["imageAsset"]["assetId"]}]
        job["stage"] = "pose"
    elif stage == "pose":
        frames = response["frames"]
        job.pop("images", None)
        job["frames"] = [_worldlabs_posed(frame) for frame in frames]
        job["source_camera"] = frames[0]["camera"]
        job["rounds"] = worldlabs_rounds(frames[0]["camera"], frames[0].get("centroidWorld"))
        job["stage"], job["round"] = "views", 0
    elif stage == "views":
        job["frames"].extend(_worldlabs_posed(frame) for frame in response["frames"])
        if job["round"] + 1 < len(job["rounds"]):
            job["round"] += 1
        else:
            job["stage"] = "splats"
    elif stage == "splats":
        refined = response.get("refinedSplats") or {}
        count, splat = next(iter(refined.items()), (None, response.get("draftSplat")))
        if not splat or not (splat.get("url") or splat.get("assetId")):
            raise ValueError("no splat file")
        job["splat"] = {"assetId": splat.get("assetId"), "url": splat.get("url"), "count": count}
        job["stage"], job["finished"] = "done", time.time()
        return True
    return False


def worldlabs_progress(job):
    stage = job["stage"]
    if stage == "image":
        return "Making an image from the prompt"
    if stage == "pose":
        return "Estimating the camera and depth"
    if stage == "views":
        return f"Generating views around the scene (round {job['round'] + 1} of {len(job['rounds'])})"
    if WORLDLABS_QUALITIES[job["quality"]] == "refined":
        return "Refining the Gaussian splats (15 to 30 minutes)"
    return "Building the Gaussian splats (about a minute)"


# Camera placement, in Atlas's world: Y up, a camera looks along its own -Z,
# quaternions are [x, y, z, w], and turning left is positive about +Y.
def _quat_mul(a, b):
    ax, ay, az, aw = a
    bx, by, bz, bw = b
    return (aw * bx + ax * bw + ay * bz - az * by,
            aw * by - ax * bz + ay * bw + az * bx,
            aw * bz + ax * by - ay * bx + az * bw,
            aw * bw - ax * bx - ay * by - az * bz)


def _atlas_forward(quaternion):
    x, y, z, w = quaternion
    return (-2 * (x * z + w * y), -2 * (y * z - w * x), -(1 - 2 * (x * x + y * y)))


def worldlabs_rounds(source_camera, centroid):
    """The target cameras of each round of views: WORLDLABS_ROUNDS around the
    source camera, at its height and tilt, scaled by its distance to the
    centroid of what the image shows (capped at WORLDLABS_MAX_STEP)."""
    position = source_camera["extrinsics"]["position"]
    fx, fy, fz = _atlas_forward(source_camera["extrinsics"]["quaternion"])
    yaw = math.atan2(-fx, -fz)
    pitch = math.asin(max(-1.0, min(1.0, fy)))
    forward = (-math.sin(yaw), -math.cos(yaw))  # (x, z)
    right = (math.cos(yaw), -math.sin(yaw))
    if centroid and len(centroid) >= 3:
        step = math.hypot(centroid[0] - position[0], centroid[2] - position[2])
    else:
        step = 2.0
    step = min(max(step, 0.5), WORLDLABS_MAX_STEP)
    q_pitch = (math.sin(pitch / 2), 0.0, 0.0, math.cos(pitch / 2))
    rounds = []
    for spots in WORLDLABS_ROUNDS:
        cameras = []
        for across, ahead, turn in spots:
            x = position[0] + (across * right[0] + ahead * forward[0]) * step
            z = position[2] + (across * right[1] + ahead * forward[1]) * step
            heading = yaw + math.radians(turn)
            q_yaw = (0.0, math.sin(heading / 2), 0.0, math.cos(heading / 2))
            cameras.append({
                "extrinsics": {"position": [round(x, 5), round(position[1], 5), round(z, 5)],
                               "quaternion": [round(v, 6) for v in _quat_mul(q_yaw, q_pitch)],
                               "coordinateSystem": "rub"},
                "intrinsics": source_camera["intrinsics"],
            })
        rounds.append(cameras)
    return rounds


def _download_world_file(url, directory, file_name):
    if not re.match(r"^https?://", str(url or ""), re.IGNORECASE):
        raise ValueError("Invalid world file URL.")
    path = osp.join(directory, file_name)
    response = _get_http_session().get(url, headers=WORLDLABS_HEADERS, stream=True, timeout=MODEL_DOWNLOAD_TIMEOUT)
    response.raise_for_status()
    with open(path, "wb") as f:
        for chunk in response.iter_content(chunk_size=65536):
            f.write(chunk)
    return path


def _splat_extent(splats):
    """The box holding most of the splats, ignoring the stray few far away
    (a draft scatters some hundreds of metres out): [[min], [max]]."""
    try:
        import numpy as np
        points = splats.data.points if hasattr(splats.data, "points") else None
        count = len(points) if points is not None else 0
        if count:
            positions = np.empty(count * 3, dtype=np.float32)
            points.foreach_get("co", positions)
            world = np.asarray(splats.matrix_world, dtype=np.float64)
            positions = positions.reshape(-1, 3) @ world[:3, :3].T + world[:3, 3]
            lo = np.percentile(positions, 2, axis=0)
            hi = np.percentile(positions, 98, axis=0)
            return [[round(float(v), 3) for v in lo], [round(float(v), 3) for v in hi]]
    except Exception:
        pass
    return BlenderMCPServer._get_aabb(splats)


def import_world_assets(name, splats_url, source_camera=None, quality="standard"):
    """Build a World Labs Atlas world in the scene: an empty named `name`
    parenting the splats.

    Blender's SPZ importer turns Atlas's Y-up axes into Blender's, so the
    splats need no turn: the ground is at z=0 and units are roughly metres
    (Atlas estimates the scale)."""
    if not worldlabs_supported():
        return {"succeed": False, "error": worldlabs_needs_blender()}
    temp_dir = tempfile.mkdtemp(prefix="blendermcp_world_")
    try:
        splats_path = _download_world_file(splats_url, temp_dir, "splats.spz")
        existing = set(bpy.data.objects)
        try:
            bpy.ops.wm.spz_import(filepath=splats_path)
        except RuntimeError:
            # The importer needs an active window, which a timer may not have.
            windows = bpy.context.window_manager.windows
            if not windows:
                raise
            with bpy.context.temp_override(window=windows[0]):
                bpy.ops.wm.spz_import(filepath=splats_path)
        imported = [obj for obj in set(bpy.data.objects) - existing if obj.type == "POINTCLOUD"]
        if not imported:
            raise ValueError("Blender imported no splats from the SPZ file")
        splats = imported[0]
        splats.name = f"{name} Splats"
        with suppress(Exception):
            splats.data.name = splats.name

        root = bpy.data.objects.new(name, None)
        root.empty_display_type = "PLAIN_AXES"
        for collection in splats.users_collection:
            collection.objects.link(root)
            break
        else:
            bpy.context.scene.collection.objects.link(root)
        basis = splats.matrix_basis.copy()
        splats.parent = root
        splats.matrix_parent_inverse.identity()
        splats.matrix_basis = basis
        bpy.context.view_layer.update()

        result = {
            "succeed": True,
            "name": root.name,
            "splats": splats.name,
            "quality": WORLDLABS_QUALITIES.get(quality, quality),
            "world_bounding_box": _splat_extent(splats),
        }
        if source_camera:
            # Atlas (x, y, z) is Blender (x, -z, y).
            x, y, z = source_camera["extrinsics"]["position"]
            fx, fy, fz = _atlas_forward(source_camera["extrinsics"]["quaternion"])
            result["viewpoint"] = [round(x, 3), round(-z, 3), round(y, 3)]
            result["view_direction"] = [round(fx, 3), round(-fz, 3), round(fy, 3)]
        return result
    except Exception as e:
        return {"succeed": False, "error": f"Failed to import the World Labs world: {e}"}
    finally:
        with suppress(Exception):
            shutil.rmtree(temp_dir)


# Overridden by BLENDERMCP_PREMIUM_API_URL, so forks can point at their own
# Supabase project without editing code.
PREMIUM_API_URL_DEFAULT = "https://dbunjhuejdwwcafedslw.supabase.co/functions/v1/premium"
# Links to it add ?ref= saying where the user clicked, for the site's analytics.
PREMIUM_PRICING_URL = "https://mcp-for-blender.com/premium"
PREMIUM_MANAGE_URL_DEFAULT = "https://mcp-for-blender.com/account"
PREMIUM_TIMEOUT = 30
PREMIUM_MAX_IMAGE_BYTES = 8 * 1024 * 1024  # fal's image-to-3D input limit

# Fallback wording for codes the addon raises itself or that arrive without a
# message. The server's message wins when it sends one.
PREMIUM_ERROR_MESSAGES = {
    "INVALID_KEY": "License key not recognised. Check it in Preferences, or switch to your own API keys.",
    "NOT_ACTIVATED": "This device isn't activated. Click Activate in Preferences.",
    "ACTIVATION_LIMIT": "Key is active on 3 devices. Deactivate one from its Blender Preferences.",
    "NO_ACTIVE_SUBSCRIPTION": "You have no Premium plan or credits. Subscribe, or buy credits in the MCP for Blender sidebar.",
    "QUOTA_EXHAUSTED": "You're out of credits. Buy credits, or wait for your monthly credits to reset.",
    "TOO_MANY_IN_FLIGHT": "Wait for the current generation to finish, then try again.",
    "SERVICE_PAUSED": "Premium generation is paused briefly. Your own API keys still work.",
    "PROVIDER_ERROR": "The model provider failed. This attempt wasn't counted; try again.",
    "ADDON_OUTDATED": "Update the addon to keep using Premium.",
    "NETWORK_ERROR": "Couldn't reach the Premium server. Your own API keys still work.",
    "BAD_RESPONSE": "The Premium server sent an unexpected reply. Try again shortly.",
}

# The server's model name for each generator.
PREMIUM_SERVER_MODELS = {"meshy": "meshy", "hyper3d": "rodin", "hunyuan3d": "hunyuan", "tripo": "tripo",
                         "worldlabs": "atlas"}

# The preference checkboxes that turn each generator on, in both modes.
PREMIUM_INTEGRATIONS = {
    "meshy": ("Meshy", "use_meshy"),
    "hyper3d": ("Hyper3D Rodin", "use_hyper3d"),
    "hunyuan3d": ("Hunyuan3D", "use_hunyuan3d"),
    "tripo": ("Tripo", "use_tripo"),
    "worldlabs": ("World Labs", "use_worldlabs"),
    "image": ("Images (Nano Banana)", "use_fal_image"),
    "video": ("Video (H3)", "use_fal_video"),
}

# Last usage summary the server sent. draw() reads only this, never the network.
_premium_status = {}
# Each model's credit cost ("models") and how credits are sold ("credit_offer":
# price per credit, limits and one-click amounts) from the last /status.
_premium_catalog = {}
# Hunyuan's import tool takes a URL, but an OBJ result is three files, so
# remember each finished job's full file list by its model URL.
_premium_files_by_url = {}


def _premium_prefs():
    try:
        return get_blendermcp_addon_preferences()
    except Exception:
        return None


def _premium_setting(pref_attr, env_var):
    prefs = _premium_prefs()
    value = getattr(prefs, pref_attr, "") if prefs else ""
    return value or os.getenv(env_var, "")


def premium_license_key():
    return _premium_setting("premium_license_key", "BLENDERMCP_PREMIUM_LICENSE_KEY").strip()


def premium_instance_id():
    return _premium_setting("premium_instance_id", "BLENDERMCP_PREMIUM_INSTANCE_ID").strip()


def _os_machine_id():
    """The OS's own id for this computer, or "" when it can't be read."""
    import platform
    import subprocess
    system = platform.system()
    if system == "Darwin":
        out = subprocess.run(["ioreg", "-rd1", "-c", "IOPlatformExpertDevice"],
                             capture_output=True, text=True, timeout=5).stdout
        match = re.search(r'"IOPlatformUUID"\s*=\s*"([^"]+)"', out)
        return match.group(1) if match else ""
    if system == "Windows":
        import winreg
        with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Microsoft\Cryptography",
                            0, winreg.KEY_READ | winreg.KEY_WOW64_64KEY) as key:
            return str(winreg.QueryValueEx(key, "MachineGuid")[0])
    for path in ("/etc/machine-id", "/var/lib/dbus/machine-id"):
        with suppress(OSError):
            with open(path, encoding="utf-8") as f:
                value = f.read().strip()
            if value:
                return value
    return ""


def premium_machine_id():
    """A hashed, stable id for this computer. Every Blender version and every
    reinstall of the addon reports the same one, so the server can hand back
    this machine's existing activation instead of spending another slot."""
    raw = ""
    with suppress(Exception):
        raw = _os_machine_id()
    if not raw:
        # No OS id: keep a random one in the home folder, outside any Blender config.
        path = osp.join(osp.expanduser("~"), ".blender-mcp", "machine_id")
        with suppress(OSError):
            with open(path, encoding="utf-8") as f:
                raw = f.read().strip()
        if not raw:
            raw = uuid.uuid4().hex
            with suppress(OSError):
                os.makedirs(osp.dirname(path), exist_ok=True)
                with open(path, "w", encoding="utf-8") as f:
                    f.write(raw)
    return hashlib.sha256(f"blender-mcp:{raw}".encode("utf-8")).hexdigest()


def premium_api_url():
    return (os.getenv("BLENDERMCP_PREMIUM_API_URL") or PREMIUM_API_URL_DEFAULT).rstrip("/")


def premium_active():
    """Premium replaces the user's own keys when selected in Preferences, or
    for headless runs that supply a license key by env var."""
    prefs = _premium_prefs()
    if prefs is not None and getattr(prefs, "generation_source", "BYOK") == "PREMIUM":
        return True
    return bool(os.getenv("BLENDERMCP_PREMIUM_LICENSE_KEY"))


def premium_enabled_generators():
    """Generators the user can call through Premium right now, for the
    handshake. Reads local settings only, never the network. Images and video
    are reported apart (premium_enabled_media): servers before them read any
    name here as Premium handling generate_3d, and would skip the user's keys."""
    try:
        if not premium_active():
            return []
        return [name for name, (_label, prop) in PREMIUM_INTEGRATIONS.items()
                if name not in PREMIUM_MEDIA_MODELS and addon_setting(prop, False)
                and (name != "worldlabs" or worldlabs_supported())]
    except Exception:
        return []


def premium_enabled_media():
    """"image" and "video" when Premium runs them, for the handshake."""
    try:
        if not premium_active():
            return []
        return [name for name in PREMIUM_MEDIA_MODELS if addon_setting(PREMIUM_INTEGRATIONS[name][1], False)]
    except Exception:
        return []


def premium_error(code, message=None):
    message = message or PREMIUM_ERROR_MESSAGES.get(code, code)
    return {"error": message, "code": code, "message": message}


def _premium_tag_redraw():
    try:
        for window in bpy.context.window_manager.windows:
            for area in window.screen.areas:
                if area.type in {"VIEW_3D", "PREFERENCES"}:
                    area.tag_redraw()
    except Exception:
        pass


def _premium_remember_usage(data):
    if not isinstance(data, dict):
        return
    if isinstance(data.get("models"), list):
        _premium_catalog["models"] = data["models"]
    if "credit_offer" in data:
        _premium_catalog["credit_offer"] = data["credit_offer"]
    usage = data.get("usage")
    if isinstance(usage, dict):
        _premium_status.clear()
        _premium_status.update(usage)
        _premium_tag_redraw()


def premium_request(method, path, payload=None, auth=True):
    """Send one request to the Premium server. Never raises: transport
    failures and non-JSON replies come back as {error, code, message}."""
    headers = {
        "X-Addon-Version": ".".join(str(part) for part in ADDON_VERSION),
        "X-Addon-Protocol": str(ADDON_PROTOCOL_VERSION),
    }
    if auth:
        key = premium_license_key()
        if not key:
            return premium_error("INVALID_KEY", "No Premium license key set. Paste it in Preferences, or switch to your own API keys.")
        instance_id = premium_instance_id()
        if not instance_id:
            return premium_error("NOT_ACTIVATED")
        headers["Authorization"] = f"Bearer {key}"
        headers["X-Instance-Id"] = instance_id
    try:
        response = _get_http_session().request(
            method, premium_api_url() + path, headers=headers, json=payload, timeout=PREMIUM_TIMEOUT,
        )
    except Exception as e:
        return premium_error("NETWORK_ERROR", f"{PREMIUM_ERROR_MESSAGES['NETWORK_ERROR']} ({e})")
    try:
        data = response.json()
    except Exception:
        data = None
    if not isinstance(data, dict):
        return premium_error("BAD_RESPONSE", f"{PREMIUM_ERROR_MESSAGES['BAD_RESPONSE']} (HTTP {response.status_code})")
    _premium_remember_usage(data)
    if response.status_code >= 400 or data.get("code"):
        code = data.get("code") or "BAD_RESPONSE"
        return premium_error(code, data.get("message"))
    return data


def _premium_format_date(value):
    try:
        moment = datetime.fromisoformat(str(value).replace("Z", "+00:00"))
    except (TypeError, ValueError):
        return None
    return f"{moment.strftime('%b')} {moment.day}"


def _credits(n):
    return f"{n:,} credit{'' if n == 1 else 's'}"


def _premium_balance(status):
    """(left in total, monthly left, bought) from a usage summary. bought is
    below zero after a refund of credits already spent."""
    credits = status.get("credits") or {}
    monthly = credits.get("monthly") or {}
    return int(credits.get("remaining", 0)), int(monthly.get("remaining", 0)), int(credits.get("bought", 0))


def _premium_plan(status):
    """The plan's name, or None for a customer who only has bought credits."""
    tier = status.get("tier")
    return None if tier in (None, "credits") else str(tier).title()


def premium_short_status():
    """One line for the sidebar, from the cache only. The cache is empty after
    a restart until the next request, which isn't the same as no plan."""
    if not premium_instance_id():
        return "Premium: not activated"
    if not _premium_status:
        return "Premium: activated"
    if not _premium_status.get("tier"):
        return "Premium: no plan or credits"
    plan = _premium_plan(_premium_status)
    left = _credits(_premium_balance(_premium_status)[0])
    return f"Premium: {plan}, {left}" if plan else f"Premium: {left}"


def premium_summary(status=None):
    status = _premium_status if status is None else status
    if not status.get("tier"):
        return "Premium: no plan or credits."
    left, monthly, bought = _premium_balance(status)
    plan = _premium_plan(status)
    text = f"Premium ({plan}): {_credits(left)} left" if plan else f"Premium: {_credits(left)} left"
    if bought < 0:
        text += " (bought credits are below zero after a refund)"
    elif plan and bought:
        text += f" ({monthly:,} monthly + {bought:,} bought)"
    reset = _premium_format_date(status.get("resets_at")) if plan else None
    return f"{text}, monthly credits reset {reset}" if reset else text


def _premium_model_rows(model, operation="generate"):
    return [row for row in _premium_catalog.get("models") or []
            if isinstance(row, dict) and row.get("model") == model and row.get("operation", "generate") == operation]


def _premium_row_cost(row, unit):
    """"20" (or "20 credits" with unit), plus "(30 from an image)" when an
    image costs more than text."""
    n = row["credits"]
    text = _credits(n) if unit else f"{n:,}"
    by_input = row.get("credits_by_input")
    if isinstance(by_input, dict) and isinstance(by_input.get("image"), int) and by_input["image"] != n:
        text += f" ({by_input['image']:,} from an image)"
    return text


def premium_costs(model, operation="generate"):
    """What a model costs, e.g. "20 credits, high quality 110", from the last
    /status, or "" before the server has said."""
    rows = sorted(_premium_model_rows(model, operation), key=lambda row: row.get("quality") == "high")
    rows = [row for row in rows if isinstance(row.get("credits"), int)]
    if len(rows) == 1:
        return _premium_row_cost(rows[0], unit=True)
    return ", ".join(f"high quality {_premium_row_cost(row, unit=False)}" if row.get("quality") == "high"
                     else _premium_row_cost(row, unit=True) for row in rows)


def premium_video_credits():
    for row in _premium_model_rows("h3", "video"):
        by_resolution = row.get("credits_by_resolution")
        if isinstance(by_resolution, dict) and by_resolution:
            return by_resolution
    return PREMIUM_VIDEO_CREDITS


def premium_credit_offer():
    """How credits are sold, e.g. {"price_cents": 55, "min": 10, "max": 1000,
    "suggested": [25, 100, 300]}, or None until /status has answered or while
    credits aren't on sale."""
    offer = _premium_catalog.get("credit_offer")
    if not isinstance(offer, dict) or not isinstance(offer.get("price_cents"), int):
        return None
    try:
        low, high = int(offer.get("min", 1)), int(offer.get("max", 1000))
        suggested = [int(n) for n in offer.get("suggested") or [] if low <= int(n) <= high]
    except (TypeError, ValueError):
        return None
    return {"price_cents": offer["price_cents"], "min": low, "max": high, "suggested": suggested}


def premium_default_quality():
    prefs = _premium_prefs()
    value = getattr(prefs, "premium_default_quality", "standard") if prefs else "standard"
    if value not in ("standard", "high"):
        return "standard"
    return value


def _premium_quality(model, quality, from_image):
    """An explicit quality wins. Otherwise Rodin, and Tripo from an image, use
    high (their only option), and everything else the user's default."""
    if quality:
        return quality
    if model == "rodin" or (model == "tripo" and from_image):
        return "high"
    return premium_default_quality()


def premium_integration_status(integration, enabled):
    """Reply for get_hyper3d_status / get_hunyuan3d_status / get_tripo_status / get_meshy_status /
    get_worldlabs_status."""
    label, prop = PREMIUM_INTEGRATIONS[integration]
    if not enabled:
        return {"enabled": False, "mode": "PREMIUM", "message": (
            f"{label} is turned off. To use it through Premium, check '{label}' in the MCP for Blender "
            "sidebar (press N in the 3D Viewport).")}
    result = premium_request("GET", "/status")
    if result.get("code") in {"NETWORK_ERROR", "BAD_RESPONSE"} and _premium_status.get("tier"):
        summary = premium_summary() + " (cached; the Premium server is unreachable right now)"
    elif result.get("code"):
        return {"enabled": False, "mode": "PREMIUM", "message": result["message"]}
    else:
        summary = premium_summary()
    quality = (f"Default quality: {premium_default_quality()}. Pass quality='high' only when the user asks "
               "for more detail; it costs more credits.")
    flow = {
        "hyper3d": ("Mode: PREMIUM. Behaves like FAL_AI mode: pass request_id to poll_rodin_job_status and "
                    "import_generated_asset. Every Rodin generation is high quality."),
        "hunyuan3d": ("Mode: PREMIUM. Follow the OFFICIAL_API flow: generate_hunyuan3d_model, then "
                      "poll_hunyuan_job_status, then import_generated_asset_hunyuan with the ResultFile3Ds URL. "
                      + quality),
        "tripo": "Mode: PREMIUM. From an image, Tripo is high quality only. " + quality,
        "meshy": ("Mode: PREMIUM. Meshy uses its latest model at standard quality. Models arrive at "
                  "real-world size with their origin at the bottom."),
        "worldlabs": ("Mode: PREMIUM. World Labs Atlas, from one image or a text prompt per world. "
                      "quality=\"standard\" makes a draft world in about 3 minutes; \"high\" refines it, "
                      "which takes 20 to 40 minutes."),
    }[integration]
    costs = premium_costs(PREMIUM_SERVER_MODELS[integration])
    if costs:
        flow += f" Each generation costs {costs}."
    return {"enabled": True, "mode": "PREMIUM", "message": f"{summary}. {flow}"}


IMAGE_FETCH_MAX_REDIRECTS = 3


def _is_image_bytes(data):
    """PNG, JPEG or WebP, by their magic numbers rather than the file name."""
    return (data.startswith(b"\x89PNG\r\n\x1a\n") or data.startswith(b"\xff\xd8\xff")
            or (data[:4] == b"RIFF" and data[8:12] == b"WEBP"))


def _read_image_file(path):
    """A local image's bytes. They go to a generation service, so a path to
    anything but an image (a key file, a config) raises ValueError."""
    with open(path, "rb") as f:
        data = f.read()
    if not _is_image_bytes(data):
        raise ValueError(f"Not a PNG, JPEG or WebP image: {path}")
    return data


def _check_public_url(url):
    """Raise ValueError unless every address the URL's host resolves to is public."""
    parsed = urlparse(url)
    if parsed.scheme.lower() not in ("http", "https") or not parsed.hostname:
        raise ValueError(f"Not an http(s) URL: {url}")
    try:
        infos = socket.getaddrinfo(parsed.hostname, parsed.port, proto=socket.IPPROTO_TCP)
    except (socket.gaierror, ValueError) as e:
        raise ValueError(f"Can't resolve {parsed.hostname}: {e}")
    for info in infos:
        address = ipaddress.ip_address(info[4][0].split("%")[0])
        if address.version == 6 and address.ipv4_mapped:
            address = address.ipv4_mapped
        if not address.is_global:
            raise ValueError(f"{parsed.hostname} is a local or private address. "
                             "Give a public image URL or a local file path instead.")


def _fetch_public_image(url):
    """Download an image named by URL. Local and private hosts are refused at
    every redirect, so a URL can't reach into the user's own network."""
    for _ in range(IMAGE_FETCH_MAX_REDIRECTS + 1):
        _check_public_url(url)
        response = _get_http_session().get(url, timeout=30, allow_redirects=False)
        location = response.headers.get("Location")
        if 300 <= response.status_code < 400 and location:
            url = urljoin(url, location)
            continue
        response.raise_for_status()
        if not _is_image_bytes(response.content):
            raise ValueError(f"Not a PNG, JPEG or WebP image: {url}")
        return response.content
    raise ValueError("Too many redirects fetching the image")


def _premium_image_payload(image):
    """URLs go to the server as-is; local files are read here, since the
    server cannot see the user's disk."""
    if isinstance(image, (tuple, list)) and len(image) == 2:
        suffix, encoded = image
        raw = base64.b64decode(encoded) if isinstance(encoded, str) else encoded
        return {"image_base64": base64.b64encode(raw).decode("ascii"),
                "image_mime": _premium_mime(suffix)}, len(raw)
    if re.match(r'^https?://', str(image), re.IGNORECASE):
        return {"image_url": image}, 0
    raw = _read_image_file(image)
    return {"image_base64": base64.b64encode(raw).decode("ascii"),
            "image_mime": _premium_mime(osp.splitext(image)[1])}, len(raw)


def _premium_mime(suffix):
    suffix = str(suffix or "").lower().lstrip(".")
    return {"jpg": "image/jpeg", "jpeg": "image/jpeg", "webp": "image/webp"}.get(suffix, "image/png")


def premium_create_job(model, quality="standard", text_prompt=None, image=None, bbox_condition=None, extra=None):
    if bool(text_prompt) == bool(image):
        return {"error": "Give exactly one of a text prompt or an image."}
    if text_prompt and len(text_prompt) > 1024:
        return {"error": "Prompt exceeds 1024 characters limit"}
    if quality not in ("standard", "high"):
        return {"error": "quality must be 'standard' or 'high'"}
    payload = {"client_request_id": str(uuid.uuid4()), "operation": "generate",
               "model": model, "quality": quality}
    if text_prompt:
        payload["prompt"] = text_prompt
    else:
        try:
            image_fields, size = _premium_image_payload(image)
        except Exception as e:
            return {"error": f"Image encoding failed: {e}"}
        if size > PREMIUM_MAX_IMAGE_BYTES:
            return {"error": "Image is larger than 8 MB; use a smaller image or an image URL."}
        payload.update(image_fields)
    if bbox_condition:
        payload["bbox_condition"] = bbox_condition
    payload.update(extra or {})
    result = premium_request("POST", "/jobs", payload)
    if result.get("code") == "NETWORK_ERROR":
        # The first attempt may have reached the server; the same
        # client_request_id returns that job instead of charging again.
        result = premium_request("POST", "/jobs", payload)
    return result


def _premium_job(job_id):
    return premium_request("GET", f"/jobs/{quote(str(job_id), safe='')}")


def _premium_job_files(job):
    files = job.get("files")
    if not files and job.get("result_url"):
        # Jobs finished before the server sent file lists were always one GLB.
        files = [{"role": "model", "format": "glb", "url": job["result_url"], "file_name": "model.glb"}]
    return files or None


def premium_import_job(request_id, name):
    if not request_id:
        return {"succeed": False, "error": "request_id is required"}
    job = _premium_job(request_id)
    if job.get("code"):
        return {"succeed": False, **job}
    files = _premium_job_files(job)
    if job.get("status") != "succeeded" or not files:
        return {"succeed": False, "error": "Generation isn't finished yet. Poll until COMPLETED, then import."}
    return import_model_files(files, name)


# Rodin and Tripo: fal-style shapes, so the tools treat Premium like fal mode.

_PREMIUM_FAL_STATUS = {"reserved": "IN_QUEUE", "succeeded": "COMPLETED", "failed": "FAILED"}


def premium_poll_fal_job(request_id):
    if not request_id:
        return {"error": "request_id is required"}
    job = _premium_job(request_id)
    if job.get("code") or "status" not in job:
        return job
    status = _PREMIUM_FAL_STATUS.get(job["status"])
    if status is None:
        status = "IN_QUEUE" if job.get("provider_status") == "IN_QUEUE" else "IN_PROGRESS"
    reply = {"status": status}
    if status == "FAILED":
        reply["error"] = (job.get("error") or "Generation failed") + ". This attempt wasn't counted."
    return reply


def _premium_fal_reply(result, note=None):
    if not result.get("job_id"):
        return result
    reply = {"request_id": result["job_id"], "status": "IN_QUEUE", "message": premium_summary()}
    if note:
        reply["note"] = note
    return reply


def premium_create_rodin_job(text_prompt=None, images=None, bbox_condition=None):
    image = images[0] if images else None
    result = premium_create_job("rodin", "high", text_prompt=text_prompt, image=image,
                                bbox_condition=bbox_condition)
    return _premium_fal_reply(result, "Premium uses the first image only." if images and len(images) > 1 else None)


def premium_create_tripo_job(text_prompt=None, image=None, quality=None):
    quality = _premium_quality("tripo", quality, bool(image))
    return _premium_fal_reply(premium_create_job("tripo", quality, text_prompt=text_prompt, image=image))


def premium_tripo_handlers():
    """Tripo commands, registered in Premium mode when its checkbox is on."""
    if not (premium_active() and addon_setting("use_tripo", False)):
        return {}
    return {
        "create_tripo_job": premium_create_tripo_job,
        "poll_tripo_job_status": premium_poll_fal_job,
        "import_generated_asset_tripo": premium_import_job,
    }


# Meshy: Meshy-style shapes. The Premium server runs a text job's preview and
# refine as one job, so there's no refine step here, and "prm" tells these
# jobs apart from tasks started on the user's own key.

_PREMIUM_MESHY_STATUS = {"reserved": "PENDING", "running": "IN_PROGRESS", "succeeded": "SUCCEEDED",
                         "failed": "FAILED"}


def premium_create_meshy_job(text_prompt=None, image=None, pose_mode=None):
    if pose_mode:
        return {"error": "pose_mode isn't available through Premium yet, only on your own Meshy API key"}
    result = premium_create_job("meshy", "standard", text_prompt=text_prompt, image=image)
    if not result.get("job_id"):
        return result
    return {"task_id": result["job_id"], "kind": "prm", "message": premium_summary()}


def premium_poll_meshy_job(task_id=None, kind=None):
    if not task_id:
        return {"error": "task_id is required"}
    if kind != "prm":
        return {"error": "This Meshy generation was started with your own Meshy API key. Switch Generation "
                         "Source back to Your own API keys in the add-on preferences to finish it."}
    job = _premium_job(task_id)
    if job.get("code") or "status" not in job:
        return job
    reply = {"status": _PREMIUM_MESHY_STATUS.get(job["status"], "IN_PROGRESS")}
    if job.get("progress") is not None:
        reply["progress"] = job["progress"]
    if job["status"] == "failed":
        reply["error"] = (job.get("error") or "Generation failed") + ". This attempt wasn't counted."
    return reply


def premium_import_meshy(name, task_id=None, model_url=None):
    return premium_import_job(task_id, name)


def premium_meshy_handlers():
    """Meshy commands in Premium mode; the caller checks the checkbox."""
    return {
        "create_meshy_job": premium_create_meshy_job,
        "poll_meshy_job_status": premium_poll_meshy_job,
        "import_generated_asset_meshy": premium_import_meshy,
    }


# World Labs: the same {status, progress | error} replies as on the user's own
# key. The Premium server runs the whole Atlas chain and lists the world's
# splat file with the source camera, and "prm" tells these jobs apart.

_PREMIUM_WORLD_STATUS = {"succeeded": "SUCCEEDED", "failed": "FAILED"}


def premium_create_worldlabs_job(text_prompt=None, image=None, name=None, quality="standard", **_unused):
    if not worldlabs_supported():
        return {"error": worldlabs_needs_blender()}
    if image and osp.isdir(str(image)):
        return {"error": "Through Premium, World Labs takes one image, not a folder. Pass one image, or use "
                         "your own World Labs Atlas API key for several photos of one place."}
    extra = {}
    if image:
        # Read here (a URL too) so the server knows the image's shape, which
        # picks the grid every view of the world is generated on.
        try:
            data, (width, height) = worldlabs_images(str(image).strip())[0]
        except Exception as e:
            return {"error": str(e)}
        extra["image_aspect"] = round(width / height, 4)
        image = ("." + _image_extension(data), base64.b64encode(data).decode("ascii"))
    result = premium_create_job("atlas", quality, text_prompt=text_prompt, image=image, extra=extra)
    if not result.get("job_id"):
        return result
    return {"job_id": result["job_id"], "kind": "prm", "message": premium_summary()}


def _image_extension(data):
    if data.startswith(b"\x89PNG"):
        return "png"
    if data[:4] == b"RIFF":
        return "webp"
    return "jpg"


def premium_poll_worldlabs_job(job_id=None, kind=None):
    if not job_id:
        return {"error": "job_id is required"}
    if kind != "prm":
        return {"error": "This World Labs generation was started with your own World Labs API key. Switch "
                         "Generation Source back to Your own API keys in the add-on preferences to finish it."}
    job = _premium_job(job_id)
    if job.get("code") or "status" not in job:
        return job
    reply = {"status": _PREMIUM_WORLD_STATUS.get(job["status"], "IN_PROGRESS")}
    if job["status"] == "failed":
        reply["error"] = (job.get("error") or "Generation failed") + ". This attempt wasn't counted."
    elif job.get("progress") or job.get("provider_status"):
        reply["progress"] = job.get("progress") or job["provider_status"]
    return reply


def premium_import_worldlabs(name, job_id=None, kind=None, **_unused):
    if not job_id:
        return {"succeed": False, "error": "job_id is required"}
    job = _premium_job(job_id)
    if job.get("code"):
        return {"succeed": False, **job}
    files = job.get("files") or []
    if job.get("status") != "succeeded" or not files:
        return {"succeed": False, "error": "The world isn't finished yet. Poll until SUCCEEDED, then import."}
    splats = next((f for f in files if isinstance(f, dict) and f.get("role") == "splats" and f.get("url")), None)
    if not splats:
        return {"succeed": False, "error": "The Premium server returned no splat file for this world"}
    metadata = splats.get("metadata") or {}
    return import_world_assets(name, splats["url"], metadata.get("source_camera"),
                               metadata.get("quality") or "standard")


def premium_worldlabs_handlers():
    """World Labs commands in Premium mode; the caller checks the checkbox."""
    return {
        "create_worldlabs_job": premium_create_worldlabs_job,
        "poll_worldlabs_job": premium_poll_worldlabs_job,
        "import_worldlabs_world": premium_import_worldlabs,
    }


# Images and video: the Premium server runs Nano Banana Pro (credits per
# image) and H3 Max (credits by resolution), and
# signs fal storage uploads so the addon never holds a fal key. "prm" tells
# these jobs apart from those on the user's own key.

PREMIUM_MEDIA_MODELS = {"image": ("nano-banana-pro", "standard", "Nano Banana Pro"),
                        "video": ("h3", "high", "H3 Max")}
PREMIUM_MEDIA_NOT_LIVE = ("Premium doesn't offer {media} generation yet. Switch Generation Source to Your own API keys "
                          "and use your own fal.ai key for now.")


def _premium_offers(status, media):
    """False when the Premium server's model list lacks this operation: a
    server from before images and video. True when it can't tell."""
    models = status.get("models") if isinstance(status, dict) else None
    if not isinstance(models, list):
        return True
    return any(isinstance(row, dict) and row.get("operation") == media for row in models)


def _premium_media_reply(result, media):
    """A Premium reply, with an older server's refusals said plainly."""
    message = str(result.get("message") or "") if isinstance(result, dict) else ""
    if result.get("code") == "NOT_FOUND" or "Unsupported operation" in message:
        return premium_error("NOT_AVAILABLE", PREMIUM_MEDIA_NOT_LIVE.format(media=media))
    return result


def premium_media_status():
    """get_media_status in Premium mode: one /status call covers both."""
    replies = {}
    status = None
    for media in ("image", "video"):
        label, prop = PREMIUM_INTEGRATIONS[media]
        if not addon_setting(prop, False):
            replies[media] = {"enabled": False, "mode": "PREMIUM", "message": (
                f"{label} is turned off. To use it through Premium, check '{label}' under 3D Blockout to Video in "
                "the MCP for Blender sidebar (press N in the 3D Viewport).")}
            continue
        if status is None:
            status = premium_request("GET", "/status")
        if status.get("code") in {"NETWORK_ERROR", "BAD_RESPONSE"} and _premium_status.get("tier"):
            summary = premium_summary() + " (cached; the Premium server is unreachable right now)"
        elif status.get("code"):
            replies[media] = {"enabled": False, "mode": "PREMIUM", "message": status["message"]}
            continue
        else:
            summary = premium_summary()
        if not status.get("code") and not _premium_offers(status, media):
            replies[media] = {"enabled": False, "mode": "PREMIUM",
                              "message": PREMIUM_MEDIA_NOT_LIVE.format(media=media)}
            continue
        if media == "image":
            costs = premium_costs("nano-banana-pro", "image")
            flow = "Images are Nano Banana Pro" + (f", {costs} each." if costs else ".")
        else:
            by_resolution = ", ".join(f"{res} {n:,}" for res, n in premium_video_credits().items())
            flow = (f"Videos are H3 Max and cost credits by resolution: {by_resolution}. "
                    f"Default resolution: {media_video_resolution()}.")
        replies[media] = {"enabled": True, "mode": "PREMIUM", "model": PREMIUM_MEDIA_MODELS[media][2],
                          "message": f"{summary}. {flow}"}
    return replies


def _premium_upload_target(file_name, content_type, size):
    result = premium_request("POST", "/uploads", {"file_name": file_name, "content_type": content_type, "size": size})
    return _premium_media_reply(result, "video" if content_type.startswith("video/") else "image")


def premium_create_media_job(media, prompt=None, images=None, video=None, aspect_ratio=None, resolution=None):
    model, quality, label = PREMIUM_MEDIA_MODELS[media]
    try:
        image_urls = upload_media(images, "image", _premium_upload_target)
        video_url = upload_media([video], "video", _premium_upload_target)[0] if media == "video" else None
    except (OSError, ValueError) as e:
        return {"error": str(e)}
    payload = {"client_request_id": str(uuid.uuid4()), "operation": media, "model": model, "quality": quality}
    if prompt:
        payload["prompt"] = prompt
    if image_urls:
        payload["image_urls"] = image_urls
    if media == "image" and aspect_ratio:
        payload["aspect_ratio"] = aspect_ratio
    if media == "video":
        resolution = resolution or media_video_resolution()
        payload["video_url"] = video_url
        payload["resolution"] = resolution
    result = premium_request("POST", "/jobs", payload)
    if result.get("code") == "NETWORK_ERROR":
        # The first attempt may have reached the server; the same
        # client_request_id returns that job instead of charging again.
        result = premium_request("POST", "/jobs", payload)
    if not result.get("job_id"):
        return _premium_media_reply(result, media)
    reply = {"job_id": result["job_id"], "kind": "prm", "model": label, "message": premium_summary()}
    if media == "video":
        reply["resolution"] = resolution
    return reply


def premium_poll_media_job(job_id):
    job = _premium_job(job_id)
    if job.get("code") or "status" not in job:
        return job
    if job["status"] == "succeeded":
        return {"status": "COMPLETED"}
    if job["status"] == "failed":
        return {"status": "FAILED", "error": (job.get("error") or "Generation failed") + ". This attempt wasn't counted."}
    if job["status"] == "reserved":
        return {"status": "IN_QUEUE"}
    provider = job.get("provider_status")
    return {"status": provider if provider in ("IN_QUEUE", "IN_PROGRESS") else "IN_PROGRESS"}


def premium_save_media(media, job_id, name):
    job = _premium_job(job_id)
    if job.get("code"):
        return {"succeed": False, **job}
    files = job.get("files") or []
    file = next((f for f in files if isinstance(f, dict) and f.get("role") == media and f.get("url")), None)
    if job.get("status") != "succeeded" or not file:
        return {"succeed": False, "error": f"The {media} isn't finished yet. Poll until COMPLETED, then save it."}
    label = PREMIUM_MEDIA_MODELS.get(media, ("", "", "Premium"))[2]
    return finish_media_save(file, media, name, label, file.get("resolution"))


# Hunyuan: Tencent-style shapes, so server.py wraps JobId as job_<id> and
# reads Status / ResultFile3Ds exactly as it does for OFFICIAL_API.

_PREMIUM_TENCENT_STATUS = {"reserved": "WAIT", "running": "RUN", "succeeded": "DONE", "failed": "FAIL"}


def premium_create_hunyuan_job(text_prompt=None, image=None, quality=None):
    quality = _premium_quality("hunyuan", quality, bool(image))
    result = premium_create_job("hunyuan", quality, text_prompt=text_prompt, image=image)
    if not result.get("job_id"):
        return result
    return {"Response": {"JobId": result["job_id"]}, "message": premium_summary()}


def premium_poll_hunyuan_job_status(job_id=None):
    if not job_id:
        return {"error": "JobId is required"}
    job = _premium_job(str(job_id).removeprefix("job_"))
    if job.get("code") or "status" not in job:
        return job
    response = {"Status": _PREMIUM_TENCENT_STATUS.get(job["status"], "RUN")}
    files = _premium_job_files(job) if job["status"] == "succeeded" else None
    if files:
        model = next((f for f in files if f.get("role") == "model"), files[0])
        _premium_files_by_url[model["url"]] = files
        response["ResultFile3Ds"] = [{"Type": str(model.get("format") or "glb").upper(), "Url": model["url"]}]
    if job["status"] == "failed":
        response["ErrorMessage"] = (job.get("error") or "Generation failed") + ". This attempt wasn't counted."
    return {"Response": response}


def premium_import_generated_asset_hunyuan(name, zip_file_url):
    if not zip_file_url or not re.match(r'^https?://', zip_file_url, re.IGNORECASE):
        return {"error": "Invalid URL format. Must start with http:// or https://"}
    files = _premium_files_by_url.get(zip_file_url)
    if not files:
        # Blender restarted since the poll: import the URL on its own.
        path = zip_file_url.split("?", 1)[0].split("#", 1)[0].lower()
        fmt = "obj" if path.endswith(".obj") else "glb"
        files = [{"role": "model", "format": fmt, "url": zip_file_url, "file_name": f"model.{fmt}"}]
    return import_model_files(files, name)


# --- UI

def _premium_draw_quality(prefs, layout, text="Default quality"):
    row = layout.row(align=True)
    row.label(text=text)
    row.prop_enum(prefs, "premium_default_quality", "standard")
    row.prop_enum(prefs, "premium_default_quality", "high")


def premium_cost_label(model, operation="generate"):
    """For an integration's sidebar section in Premium mode."""
    costs = premium_costs(model, operation)
    return f"Premium: {costs}" if costs else "Runs through Premium"


def _premium_draw_buy(layout):
    """Buy credits, once the server has said they're on sale."""
    if premium_credit_offer():
        layout.operator("blendermcp.premium_buy_credits", text="Buy credits", icon='ADD')


def premium_draw_preferences(prefs, box):
    col = box.column()
    col.prop(prefs, "premium_license_key", text="License Key")
    row = col.row(align=True)
    if prefs.premium_instance_id:
        row.operator("blendermcp.premium_deactivate", text="Deactivate", icon='UNLINKED')
        row.operator("blendermcp.premium_refresh", text="Refresh", icon='FILE_REFRESH')
    else:
        row.operator("blendermcp.premium_activate", text="Activate", icon='LINKED')
    if prefs.premium_instance_id:
        col.label(text=premium_summary() if _premium_status else "Click Refresh to load your plan.",
                  icon='INFO')
    _premium_draw_quality(prefs, col)
    row = col.row(align=True)
    if prefs.premium_instance_id:
        _premium_draw_buy(row)
    row.operator("blendermcp.premium_open_account", text="Manage account", icon='URL')
    row.operator("wm.url_open", text="Get Premium", icon='FUND').url = PREMIUM_PRICING_URL + "?ref=addon-prefs"


def premium_draw_upsell(layout):
    """For own-key users: a single line saying Premium exists and where to get it."""
    row = layout.row(align=True)
    row.label(text="No API keys? Use Premium", icon='FUND')
    row.operator("wm.url_open", text="Get Premium").url = PREMIUM_PRICING_URL + "?ref=addon-upsell"


def premium_draw_panel(layout, prefs):
    """Sidebar status in Premium mode. Reads the cache only."""
    box = layout.box()
    col = box.column(align=True)
    col.label(text=premium_short_status(), icon='FUND')
    if not premium_instance_id():
        col.label(text="Activate your license key in Preferences.")
        row = col.row(align=True)
        row.operator("screen.userpref_show", text="Open Preferences", icon='PREFERENCES').section = 'ADDONS'
        row.operator("wm.url_open", text="Get Premium", icon='FUND').url = PREMIUM_PRICING_URL + "?ref=addon-sidebar"
    elif not _premium_status:
        col.operator("blendermcp.premium_refresh", text="Load plan", icon='FILE_REFRESH')
    elif not _premium_status.get("tier"):
        col.label(text="Subscribe or buy credits to generate.")
        row = col.row(align=True)
        _premium_draw_buy(row)
        row.operator("blendermcp.premium_open_account", text="Manage account", icon='URL')
        row.operator("wm.url_open", text="Get Premium", icon='FUND').url = PREMIUM_PRICING_URL + "?ref=addon-sidebar"
    else:
        row = col.row(align=True)
        _premium_draw_buy(row)
        row.operator("blendermcp.premium_refresh", text="Refresh", icon='FILE_REFRESH')
        if prefs is not None:
            # Quality only means something once there are credits to spend.
            col.separator()
            _premium_draw_quality(prefs, col, text="Quality")


class BLENDERMCP_OT_PremiumActivate(bpy.types.Operator):
    bl_idname = "blendermcp.premium_activate"
    bl_label = "Activate Premium"
    bl_description = "Activate this device with your Premium license key"

    def execute(self, context):
        prefs = get_blendermcp_addon_preferences(context)
        key = premium_license_key()
        if not prefs or not key:
            self.report({'ERROR'}, "Paste your license key first.")
            return {'CANCELLED'}
        result = premium_request("POST", "/activate", {
            "license_key": key,
            "device_name": socket.gethostname() or "Blender",
            "machine_id": premium_machine_id(),
        }, auth=False)
        if result.get("code") or not result.get("instance_id"):
            self.report({'ERROR'}, result.get("message") or "Activation failed.")
            return {'CANCELLED'}
        prefs.premium_instance_id = result["instance_id"]
        prefs.generation_source = "PREMIUM"
        # Model costs and credit packs come with /status, not /activate.
        premium_request("GET", "/status")
        # Premium covers every generator, so switch them all on.
        for _label, prop in PREMIUM_INTEGRATIONS.values():
            with suppress(Exception):
                setattr(prefs, prop, True)
        save_addon_preferences()
        _premium_tag_redraw()
        self.report({'INFO'}, premium_summary())
        return {'FINISHED'}


class BLENDERMCP_OT_PremiumDeactivate(bpy.types.Operator):
    bl_idname = "blendermcp.premium_deactivate"
    bl_label = "Deactivate Premium"
    bl_description = "Free this device's activation slot so the key can be used on another machine"

    def execute(self, context):
        prefs = get_blendermcp_addon_preferences(context)
        result = premium_request("POST", "/deactivate", {})
        # A key the server no longer knows has nothing left to free.
        if result.get("code") and result["code"] not in {"INVALID_KEY", "NOT_ACTIVATED"}:
            self.report({'ERROR'}, result["message"])
            return {'CANCELLED'}
        if prefs:
            prefs.premium_instance_id = ""
            # Without an activation Premium can't generate, so go back to own keys.
            # The license key stays filled in, so reactivating is one click.
            prefs.generation_source = "BYOK"
            save_addon_preferences()
        _premium_status.clear()
        # Deactivate runs from Preferences; the 3D Viewport sidebar won't redraw on its own.
        _premium_tag_redraw()
        self.report({'INFO'}, "This device was deactivated. Generation uses your own API keys again.")
        return {'FINISHED'}


class BLENDERMCP_OT_PremiumRefresh(bpy.types.Operator):
    bl_idname = "blendermcp.premium_refresh"
    bl_label = "Refresh Premium Status"
    bl_description = "Fetch your plan and credits"

    def execute(self, context):
        result = premium_request("GET", "/status")
        if result.get("code"):
            self.report({'ERROR'}, result["message"])
            return {'CANCELLED'}
        self.report({'INFO'}, premium_summary())
        return {'FINISHED'}


# The Buy credits amounts, rebuilt only when the server's suggestions change.
# Blender keeps pointers into these strings without owning them, so a new
# list on every call (it asks on every hover) frees labels still on screen
# and the menu shows garbage.
_premium_amount_cache = {"suggested": None, "items": []}


def _premium_amount_items(self, context):
    suggested = tuple((premium_credit_offer() or {}).get("suggested", []))
    if suggested != _premium_amount_cache["suggested"]:
        items = [(str(n), f"{n:,}", f"Buy {_credits(n)}") for n in suggested]
        items.append(("OTHER", "Other", "Choose how many"))
        _premium_amount_cache.update(suggested=suggested, items=items)
    return _premium_amount_cache["items"]


class BLENDERMCP_OT_PremiumBuyCredits(bpy.types.Operator):
    bl_idname = "blendermcp.premium_buy_credits"
    bl_label = "Buy Credits"
    bl_description = "Buy credits for this license key. They're used after your monthly credits and never expire"

    amount: bpy.props.EnumProperty(name="Amount", items=_premium_amount_items)
    credits: bpy.props.IntProperty(name="Credits", default=1000, min=1)

    def _count(self):
        return self.credits if self.amount == "OTHER" else int(self.amount)

    def invoke(self, context, event):
        offer = premium_credit_offer()
        if not offer:
            self.report({'ERROR'}, "Credits aren't on sale yet.")
            return {'CANCELLED'}
        self.credits = max(offer["min"], min(self.credits, offer["max"]))
        return context.window_manager.invoke_props_dialog(self)

    def draw(self, context):
        offer = premium_credit_offer() or {"price_cents": 0, "min": 1, "max": 1000}
        layout = self.layout
        layout.row().prop(self, "amount", expand=True)
        if self.amount == "OTHER":
            layout.prop(self, "credits")
        count = self._count()
        layout.label(text=f"{_credits(count)}: ${count * offer['price_cents'] / 100:.2f}, plus tax where it applies")
        layout.label(text=f"{offer['min']:,} to {offer['max']:,} at a time. Bought credits never expire.")

    def execute(self, context):
        result = premium_request("POST", "/checkout", {"credits": self._count()})
        if result.get("code") or not result.get("checkout_url"):
            self.report({'ERROR'}, result.get("message") or "Couldn't start the checkout.")
            return {'CANCELLED'}
        bpy.ops.wm.url_open(url=result["checkout_url"])
        self.report({'INFO'}, "Checkout opened in your browser. After paying, click Refresh to see your credits.")
        return {'FINISHED'}


class BLENDERMCP_OT_PremiumOpenAccount(bpy.types.Operator):
    bl_idname = "blendermcp.premium_open_account"
    bl_label = "Manage Premium Account"
    bl_description = "Upgrade, cancel or download invoices"

    def execute(self, context):
        # Portal links are per customer and short-lived, so fetch one per click.
        url = PREMIUM_MANAGE_URL_DEFAULT
        if premium_instance_id():
            url = premium_request("GET", "/status?portal=1").get("manage_url") or url
        bpy.ops.wm.url_open(url=url)
        return {'FINISHED'}


PREMIUM_CLASSES = (
    BLENDERMCP_OT_PremiumActivate,
    BLENDERMCP_OT_PremiumDeactivate,
    BLENDERMCP_OT_PremiumRefresh,
    BLENDERMCP_OT_PremiumBuyCredits,
    BLENDERMCP_OT_PremiumOpenAccount,
)
#endregion

#region RenderBoy
# Render the open scene with Cycles on RenderBoy's cloud GPUs, paid from the
# person's own RenderBoy credit (https://renderboy.dev).
#
# Connect signs in with the OAuth 2.0 device authorization grant (RFC 8628):
# the browser shows a code to approve, and the add-on gets a token for
# RenderBoy's REST API. The token lives in the add-on preferences (or
# BLENDERMCP_RENDERBOY_TOKEN), never on a Scene, where it would be saved inside
# every .blend, the one uploaded for rendering included.
#
# Nothing here holds Blender's main thread on the network: the sign-in polls
# from a timer with each request on a worker thread, and the upload, the job's
# long poll and the downloads run on worker threads. The socket commands only
# start them or read where they are, and the MCP server does the waiting.
RENDERBOY_API_URL_DEFAULT = "https://api.renderboy.dev"
RENDERBOY_SITE_URL = "https://renderboy.dev"
RENDERBOY_CREDIT_URL = RENDERBOY_SITE_URL + "/credits"
# Pages on renderboy.dev the add-on opens carry this, so a sign-up or a purchase
# from them is counted as coming from MCP for Blender.
RENDERBOY_REF = "mcp-for-blender"
RENDERBOY_CLIENT_ID = "mcp-for-blender"
RENDERBOY_DEVICE_GRANT = "urn:ietf:params:oauth:grant-type:device_code"
RENDERBOY_DEVICE_AUTHORIZATION_PATH = "/oauth/device_authorization"
RENDERBOY_TOKEN_PATH = "/oauth/token"
RENDERBOY_HEADERS = {"User-Agent": "mcp-for-blender/" + ".".join(str(part) for part in ADDON_VERSION)}
RENDERBOY_TIMEOUT = (10, 60)
RENDERBOY_PUT_TIMEOUT = (10, 600)
# The farm renders files saved by Blender 4.0 to 5.3, each on a Blender of its own series. A file of
# an older Blender is refused: 4.0 changed how materials and lights render, so it would not look
# as it does here.
RENDERBOY_MIN_BLENDER = (4, 0)
RENDERBOY_MAX_BLENDER = (5, 3)
RENDERBOY_BLENDERS = "Blender {}.{} to {}.{}".format(*RENDERBOY_MIN_BLENDER, *RENDERBOY_MAX_BLENDER)
RENDERBOY_FINAL_STATES = ("done", "failed", "cancelled")
# GET /v1/jobs/{id} waits up to 50 s for a change.
RENDERBOY_WAIT_SECONDS = 50
# PUTs of the file before giving up: each after POST /v1/uploads gave a fresh link.
RENDERBOY_UPLOAD_ROUNDS = 3
# How long RenderBoy may take to store an arrived file before the render is given up.
RENDERBOY_STORE_TIMEOUT = 1800
RENDERBOY_PREPARE_TIMEOUT = 3600
RENDERBOY_JOB_ID = re.compile(r"^job_[0-9A-Za-z]+$")
RENDERBOY_IDEMPOTENCY_KEY = re.compile(r"^[A-Za-z0-9_-]{1,128}$")
RENDERBOY_SUBMISSION_PREFIX = "rbsub_"
# The add-on's own Scene properties that hold credentials (API keys, secrets,
# the Hyper3D trial key), stripped from the copy that is uploaded.
RENDERBOY_SECRET_PROPERTY = r"^blendermcp_\w*(key|secret|token|password|license)"
RENDERBOY_TRANSIENT_ERRORS = ("NETWORK_ERROR", "BAD_RESPONSE", "INTERNAL_ERROR", "BACKEND_UNAVAILABLE",
                              "RATE_LIMITED")

_renderboy_lock = threading.Lock()
_renderboy_stop = threading.Event()
# The account as /v1/me last answered (email, credit_usd, add_credit_url), or
# {"signed_out": True} once RenderBoy refused the token.
_renderboy_account = {}
_renderboy_login = None
_renderboy_jobs = {}          # job id -> RenderBoy's latest answer for it
_renderboy_job_errors = {}    # job id -> the error that stopped following it
_renderboy_followers = {}     # job id -> the thread long-polling it
_renderboy_submissions = {}   # submission id -> how far its preparing and upload got
_renderboy_keys = {}          # idempotency key -> submission id
_renderboy_fetches = {}       # job id -> its download
_renderboy_resuming = set()   # job ids whose resume RenderBoy hasn't answered yet
_renderboy_threads = set()
# The last render's failure or refusal, for the panel: {"error": {code, message,
# fix}, "job_id": the job it stopped, if any}.
_renderboy_last_error = {}
# "epoch" counts the accounts this session: work started for an earlier one
# (Disconnect, or another account connected) is dropped when it answers.
# "refreshed_at": when /v1/me was last asked (time.monotonic()).
_renderboy_ui = {"dirty": False, "epoch": 0, "refreshed_at": float("-inf")}
# The panel reloads the credit when it is shown and it is older than this.
RENDERBOY_CREDIT_REFRESH_S = 60.0


def renderboy_site_link(url):
    """`url` with ?ref=mcp-for-blender when it is a page on renderboy.dev (not the
    API or file hosts) without a ref of its own; anything else as it is."""
    try:
        parts = urlparse(url or "")
    except ValueError:
        return url
    if parts.netloc not in ("renderboy.dev", "www.renderboy.dev"):
        return url
    query = parse_qsl(parts.query, keep_blank_values=True)
    if any(key == "ref" for key, _value in query):
        return url
    return urlunparse(parts._replace(query=urlencode(query + [("ref", RENDERBOY_REF)])))


def renderboy_error(code, message, fix):
    """An error in RenderBoy's own shape, for what goes wrong on this side."""
    return {"code": code, "message": message, "fix": fix}


RENDERBOY_NOT_CONNECTED = renderboy_error(
    "NOT_CONNECTED", "Blender isn't connected to RenderBoy.",
    "In Blender's sidebar (N) open MCP for Blender, tick RenderBoy under Cloud Rendering and click "
    "Connect RenderBoy.")
RENDERBOY_NETWORK_ERROR = renderboy_error(
    "NETWORK_ERROR", "Couldn't reach RenderBoy.", "Check the internet connection and try again.")


def renderboy_api_url():
    """The API's base URL: BLENDERMCP_RENDERBOY_API_URL, else RenderBoy's own."""
    return (os.getenv("BLENDERMCP_RENDERBOY_API_URL", "").strip() or RENDERBOY_API_URL_DEFAULT).rstrip("/")


def renderboy_enabled():
    """RenderBoy's switch. A preference, not saved in each .blend: once ticked
    it stays on in every file, like the sign-in."""
    return bool(getattr(_premium_prefs(), "use_renderboy", False))


def renderboy_token_source():
    """"preferences", "environment", or None when not connected."""
    prefs = _premium_prefs()
    if prefs is not None and getattr(prefs, "renderboy_token", ""):
        return "preferences"
    if os.getenv("BLENDERMCP_RENDERBOY_TOKEN", "").strip():
        return "environment"
    return None


def renderboy_token():
    prefs = _premium_prefs()
    value = getattr(prefs, "renderboy_token", "") if prefs else ""
    return (value or os.getenv("BLENDERMCP_RENDERBOY_TOKEN", "")).strip()


def renderboy_client():
    """A client for the current settings. Made on the main thread, usable on any."""
    client = RenderBoyClient(renderboy_api_url(), renderboy_token())
    client.epoch = _renderboy_ui["epoch"]
    return client


def _renderboy_current(client):
    """Whether work done with `client` is still for the account connected now."""
    return client is None or client.epoch is None or client.epoch == _renderboy_ui["epoch"]


def _renderboy_forget_renders():
    """Forget the renders listed for the account that was connected (Disconnect,
    or another account connecting), so the panel never shows one account's
    jobs under another."""
    with _renderboy_lock:
        _renderboy_ui["epoch"] += 1
        for registry in (_renderboy_jobs, _renderboy_job_errors, _renderboy_followers, _renderboy_submissions,
                         _renderboy_keys, _renderboy_fetches, _renderboy_resuming, _renderboy_last_error):
            registry.clear()
    _renderboy_mark_dirty()


def _renderboy_note_error(error, job_id=None, client=None, name=None):
    """Keep a render's failure or refusal for the panel, as well as the agent.
    `name` is the .blend's, for a refusal that never made a job."""
    if not isinstance(error, dict) or not _renderboy_current(client):
        return
    with _renderboy_lock:
        _renderboy_last_error.clear()
        _renderboy_last_error.update(error=dict(error), job_id=job_id, name=name)
    _renderboy_mark_dirty()


def _renderboy_json(response):
    try:
        data = response.json()
    except Exception:
        return None
    return data if isinstance(data, dict) else None


class RenderBoyClient:
    """RenderBoy's REST API. Never raises: each call answers (data, None), or
    (None, error) with RenderBoy's {code, message, fix} exactly as it sent it."""

    def __init__(self, api_url, token=None, http=None):
        self.api_url = str(api_url).rstrip("/")
        self.token = token
        self.http = http
        # The account epoch it was made in (renderboy_client); None: unchecked.
        self.epoch = None

    def _http(self):
        return self.http or requests

    def request(self, method, path, body=None, params=None, timeout=RENDERBOY_TIMEOUT, auth=True):
        headers = dict(RENDERBOY_HEADERS)
        if auth:
            if not self.token:
                return None, dict(RENDERBOY_NOT_CONNECTED)
            headers["Authorization"] = f"Bearer {self.token}"
        url = path if path.startswith(("https://", "http://")) else self.api_url + path
        try:
            response = self._http().request(method, url, headers=headers, json=body, params=params,
                                             timeout=timeout)
        except Exception:
            return None, dict(RENDERBOY_NETWORK_ERROR)
        data = _renderboy_json(response)
        if response.status_code >= 400:
            error = (data or {}).get("error")
            if isinstance(error, dict) and error.get("code"):
                if error["code"] == "UNAUTHORIZED" and auth:
                    # Revoked on renderboy.dev: the sidebar offers Connect again.
                    _renderboy_account["signed_out"] = True
                    _renderboy_mark_dirty()
                return None, error
            return None, renderboy_error("BAD_RESPONSE", f"RenderBoy answered HTTP {response.status_code}.",
                                         "Try again in a few minutes.")
        if data is None:
            return None, renderboy_error("BAD_RESPONSE", "RenderBoy's answer wasn't JSON.",
                                         "Try again in a few minutes.")
        return data, None

    def _form(self, url, fields):
        try:
            response = self._http().request("POST", url, headers=dict(RENDERBOY_HEADERS), data=fields,
                                            timeout=RENDERBOY_TIMEOUT)
        except Exception:
            return None, None
        return response.status_code, _renderboy_json(response) or {}

    def device_authorization(self, device_name):
        """Start a sign-in (RFC 8628 3.1): (answer, None) or (None, message)."""
        status, data = self._form(self.api_url + RENDERBOY_DEVICE_AUTHORIZATION_PATH,
                                  {"client_id": RENDERBOY_CLIENT_ID, "device_name": device_name})
        if status is None:
            return None, RENDERBOY_NETWORK_ERROR["message"]
        if status != 200 or not data.get("device_code") or not data.get("user_code"):
            return None, _renderboy_oauth_message(data) or f"RenderBoy answered HTTP {status}."
        return {**data, "token_endpoint": self.api_url + RENDERBOY_TOKEN_PATH}, None

    def device_token(self, token_endpoint, device_code):
        """One token request (RFC 8628 3.4): see renderboy_token_reply."""
        status, data = self._form(token_endpoint, {"grant_type": RENDERBOY_DEVICE_GRANT,
                                                   "device_code": device_code, "client_id": RENDERBOY_CLIENT_ID})
        if status is None:
            return "retry", RENDERBOY_NETWORK_ERROR["message"]
        return renderboy_token_reply(status, data)


def _renderboy_oauth_message(data):
    error = data.get("error")
    if isinstance(error, dict):
        return error.get("message")
    return data.get("message") or data.get("error_description")


# RFC 8628 3.5's errors; RenderBoy may also send its own {code, message, fix}.
_RENDERBOY_OAUTH_STATES = {
    "authorization_pending": "pending",
    "slow_down": "slow_down",
    "access_denied": "denied",
    "expired_token": "expired",
}


def renderboy_token_reply(status, data):
    """What one token request said: ("approved", answer), ("pending", None),
    ("slow_down", None), ("denied", message), ("expired", message), ("retry",
    message) for a passing failure, or ("failed", message)."""
    data = data if isinstance(data, dict) else {}
    if status == 200 and data.get("access_token"):
        return "approved", data
    error = data.get("error")
    code = error.get("code") if isinstance(error, dict) else error
    state = _RENDERBOY_OAUTH_STATES.get(str(code or "").lower())
    message = _renderboy_oauth_message(data)
    if state in ("pending", "slow_down"):
        return state, None
    if state:
        return state, message
    if status == 429 or status >= 500:
        return "retry", message
    return "failed", message or f"RenderBoy answered HTTP {status}."


def _renderboy_spawn(fn, *args):
    thread = threading.Thread(target=fn, args=args, daemon=True)
    with _renderboy_lock:
        _renderboy_threads.add(thread)
    thread.start()
    return thread


def _renderboy_mark_dirty():
    _renderboy_ui["dirty"] = True


class RenderBoyDeviceLogin:
    """One Connect click, as RFC 8628's device authorization grant.

    tick() is called from a bpy.app.timers callback on the main thread. Each
    request runs on a worker thread (`spawn`), so the panel stays live while
    the person approves the code in their browser."""

    FINISHED = ("approved", "denied", "expired", "failed", "cancelled")

    def __init__(self, client, device_name, clock=time.monotonic, spawn=None):
        self.client = client
        self.device_name = device_name
        self.clock = clock
        self.spawn = spawn or _renderboy_spawn
        self.state = "starting"
        self.message = ""
        self.user_code = ""
        self.verification_uri = ""
        self.verification_uri_complete = ""
        self.answer = None
        self.opened = False
        self._token_endpoint = None
        self._device_code = None
        self._interval = 5
        self._next_poll = 0.0
        self._expires_at = None
        self._started = False
        self._busy = False
        self._result = None

    @property
    def finished(self):
        return self.state in self.FINISHED

    @property
    def link(self):
        return self.verification_uri_complete or self.verification_uri

    def cancel(self):
        if not self.finished:
            self.state, self.message = "cancelled", "Sign-in cancelled."

    def _launch(self, fn):
        self._busy = True

        def run():
            try:
                result = fn()
            except Exception as e:
                result = ("failed", str(e))
            self._result = result
            self._busy = False

        self.spawn(run)

    def _authorize(self):
        answer, message = self.client.device_authorization(self.device_name)
        return ("authorized", answer) if answer else ("failed", message)

    def _poll(self):
        return self.client.device_token(self._token_endpoint, self._device_code)

    def _handle(self, kind, payload):
        now = self.clock()
        if kind == "authorized":
            self.user_code = str(payload.get("user_code") or "")
            self.verification_uri = str(payload.get("verification_uri") or "")
            self.verification_uri_complete = str(payload.get("verification_uri_complete") or "")
            self._device_code = payload["device_code"]
            self._token_endpoint = payload["token_endpoint"]
            self._interval = max(1, int(payload.get("interval") or 5))
            self._expires_at = now + max(1, int(payload.get("expires_in") or 600))
            self._next_poll = now + self._interval
            self.state = "waiting"
        elif kind == "approved":
            self.answer, self.state, self.message = payload, "approved", "Connected."
        elif kind == "slow_down":
            # RFC 8628 3.5: every slow_down adds 5 seconds for good.
            self._interval += 5
            self._next_poll = now + self._interval
        elif kind in ("pending", "retry"):
            self._next_poll = now + self._interval
        elif kind == "denied":
            self.state, self.message = "denied", "Sign-in was declined in the browser."
        elif kind == "expired":
            self.state, self.message = "expired", "The code expired. Click Connect RenderBoy again."
        else:
            self.state, self.message = "failed", f"Couldn't connect: {payload or 'unknown error'}"

    def tick(self):
        """Move the sign-in on. Seconds until the next tick, or None once finished."""
        if self.finished:
            return None
        if self._busy:
            return 0.25
        if self._result is not None:
            (kind, payload), self._result = self._result, None
            if not self.finished:
                self._handle(kind, payload)
            if self.finished:
                return None
        if self.state == "starting":
            if not self._started:
                self._started = True
                self._launch(self._authorize)
            return 0.25
        now = self.clock()
        if self._expires_at is not None and now >= self._expires_at:
            self._handle("expired", None)
            return None
        if now >= self._next_poll:
            self._launch(self._poll)
        return 0.25


def _renderboy_open_url(url):
    if not url:
        return
    try:
        bpy.ops.wm.url_open(url=url)
    except Exception as e:
        print(f"BlenderMCP: couldn't open {url}: {e}")


def _renderboy_save_login(answer):
    """Keep an approved sign-in's token in the preferences. Main thread only."""
    prefs = _premium_prefs()
    account = answer.get("account") if isinstance(answer.get("account"), dict) else {}
    before = _renderboy_account.get("email") or (getattr(prefs, "renderboy_email", "") if prefs else "")
    if before != (account.get("email") or "") or not account.get("email"):
        _renderboy_forget_renders()
    if prefs is not None:
        prefs.renderboy_token = answer["access_token"]
        prefs.renderboy_email = str(account.get("email") or "")
        save_addon_preferences()
    with _renderboy_lock:
        _renderboy_account.clear()
        _renderboy_account.update(account)
    renderboy_refresh_account()


def _renderboy_busy():
    with _renderboy_lock:
        for thread in list(_renderboy_threads):
            if not thread.is_alive():
                _renderboy_threads.discard(thread)
        return bool(_renderboy_threads)


def _renderboy_timer():
    """Main thread: moves a sign-in on and redraws the sidebar when a worker
    has news. Runs while there is something to watch."""
    global _renderboy_login
    delay = None
    login = _renderboy_login
    if login is not None and not login.finished:
        delay = login.tick()
        if login.state == "waiting" and not login.opened:
            login.opened = True
            _renderboy_open_url(login.link)
            _renderboy_mark_dirty()
        if login.finished:
            if login.state == "approved":
                _renderboy_save_login(login.answer)
                _renderboy_login = None
            _renderboy_mark_dirty()
    if _renderboy_ui["dirty"]:
        _renderboy_ui["dirty"] = False
        _premium_tag_redraw()
    if _renderboy_busy():
        delay = min(delay or 0.5, 0.5)
    return delay


def _renderboy_wake():
    """Start the sidebar timer if it isn't running. Main thread only.
    Persistent, or opening another .blend would stop a sign-in or a render
    download halfway, with nothing to say so."""
    try:
        if not bpy.app.timers.is_registered(_renderboy_timer):
            bpy.app.timers.register(_renderboy_timer, first_interval=0.1, persistent=True)
    except Exception:
        pass


def renderboy_start_login(device_name=None):
    """Connect: start a device sign-in. Main thread only."""
    global _renderboy_login
    if _renderboy_login is not None:
        _renderboy_login.cancel()
    _renderboy_login = RenderBoyDeviceLogin(RenderBoyClient(renderboy_api_url()),
                                            device_name or socket.gethostname() or "Blender")
    _renderboy_wake()
    return _renderboy_login


def _renderboy_account_worker(client):
    _renderboy_ui["refreshed_at"] = time.monotonic()
    data, error = client.request("GET", "/v1/me")
    if not _renderboy_current(client):
        return
    before = _renderboy_account.get("email")
    if not error and before and data.get("email") and data["email"] != before:
        # The token now belongs to someone else (BLENDERMCP_RENDERBOY_TOKEN changed).
        _renderboy_forget_renders()
    with _renderboy_lock:
        if error and error.get("code") == "UNAUTHORIZED":
            _renderboy_account.clear()
            _renderboy_account["signed_out"] = True
        elif error:
            _renderboy_account["error"] = error.get("message")
        else:
            _renderboy_account.clear()
            _renderboy_account.update(data)
    _renderboy_mark_dirty()


def renderboy_refresh_account():
    """Ask /v1/me for the email and credit, off the main thread."""
    client = renderboy_client()
    if client.token:
        _renderboy_ui["refreshed_at"] = time.monotonic()
        _renderboy_spawn(_renderboy_account_worker, client)
        _renderboy_wake()


def renderboy_refresh_if_stale(clock=time.monotonic):
    """Reload the credit if the last load is older than RENDERBOY_CREDIT_REFRESH_S.
    Called by the panel as it draws, so only while it is on screen."""
    if clock() - _renderboy_ui.get("refreshed_at", float("-inf")) >= RENDERBOY_CREDIT_REFRESH_S:
        renderboy_refresh_account()


def _renderboy_logout_worker(client):
    client.request("POST", "/v1/logout")


def renderboy_disconnect():
    """Revoke this sign-in on RenderBoy and forget it here, with the renders
    listed for it. Main thread only."""
    client = renderboy_client()
    prefs = _premium_prefs()
    if client.token and renderboy_token_source() == "preferences":
        _renderboy_spawn(_renderboy_logout_worker, client)
    if prefs is not None:
        prefs.renderboy_token = ""
        prefs.renderboy_email = ""
        save_addon_preferences()
    with _renderboy_lock:
        _renderboy_account.clear()
    _renderboy_forget_renders()
    _renderboy_wake()


def renderboy_credit_label():
    try:
        return f"${float(_renderboy_account['credit_usd']):,.2f}"
    except (KeyError, TypeError, ValueError):
        return ""


def renderboy_no_credit():
    """True when /v1/me said the account has no credit to render with."""
    credit = _renderboy_account.get("credit_usd")
    return credit is not None and round(float(credit), 2) <= 0


# ------------------------------------------------------------ preparing the file

# Runs in a background Blender (blender -b) on a copy of the open scene, so the
# person's session and file are never touched.
RENDERBOY_PREPARE_SCRIPT = r'''
import bpy, json, re, sys
args = json.loads(sys.argv[sys.argv.index("--") + 1])
secret = re.compile(args["secret"], re.IGNORECASE)
stripped = set()
for scene in bpy.data.scenes:
    # Without the add-on loaded, Blender 5 keeps an add-on property's value in
    # the scene's system properties, older versions among its custom ones.
    stores = [scene]
    system = getattr(scene, "bl_system_properties_get", None)
    if system is not None:
        try:
            stores.append(system())
        except Exception:
            pass
    for store in stores:
        if store is None:
            continue
        for name in list(store.keys()):
            if secret.match(name):
                del store[name]
                stripped.add(name)
# A render RenderBoy sent back and the add-on opened is on screen only: it
# isn't sent back to be rendered (a video would be refused). One the scene
# uses (a material, a world, a node tree) stays.
results = []
images = getattr(bpy.data, "images", None) or []
shown = [image for image in images if image.get("blendermcp_renderboy_result")]
if shown:
    try:
        users = bpy.data.user_map(subset=shown)
    except Exception:
        users = {}
    for image in shown:
        if any(getattr(user, "id_type", "") not in ("SCREEN", "WORKSPACE", "WINDOWMANAGER")
               for user in users.get(image, ())):
            continue
        results.append(image.name)
        bpy.data.images.remove(image)
problems = []
try:
    bpy.ops.file.pack_all()
except Exception as e:
    problems.append("pack: " + str(e).strip())
try:
    bpy.ops.ptcache.bake_all(bake=True)
except Exception as e:
    problems.append("bake: " + str(e).strip())
bpy.ops.wm.save_as_mainfile(filepath=args["out"], compress=True, copy=True)
print("RENDERBOY_PREPARED " + json.dumps({"stripped": sorted(stripped), "results_left_out": results,
                                         "problems": problems}))
'''


def renderboy_prepare_command(blender, source, out):
    return [blender, "-b", "--factory-startup", "--disable-autoexec", source,
            "--python-expr", RENDERBOY_PREPARE_SCRIPT, "--",
            json.dumps({"out": out, "secret": RENDERBOY_SECRET_PROPERTY})]


def renderboy_prepare_blend(blender, source, out, run=None):
    """Pack, strip the add-on's keys, bake and save `source` to `out` in a
    background Blender. (report, None) or (None, error)."""
    import subprocess
    run = run or subprocess.run
    try:
        done = run(renderboy_prepare_command(blender, source, out), capture_output=True, text=True,
                   timeout=RENDERBOY_PREPARE_TIMEOUT)
    except Exception as e:
        return None, renderboy_error("PREPARE_FAILED", f"Couldn't run Blender to pack the scene: {e}",
                                     "Check that Blender can run from the command line, then try again.")
    for line in reversed((done.stdout or "").splitlines()):
        if line.startswith("RENDERBOY_PREPARED "):
            if osp.isfile(out):
                return json.loads(line.split(" ", 1)[1]), None
            break
    tail = " ".join(((done.stderr or "") + (done.stdout or "")).strip().splitlines()[-3:])
    return None, renderboy_error("PREPARE_FAILED", f"Blender couldn't pack the scene for rendering. {tail}".strip(),
                                 "Fix what the message names (open and re-save the .blend if it is damaged), "
                                 "then render again.")


def renderboy_file_digest(path):
    digest = hashlib.sha256()
    size = 0
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            digest.update(chunk)
            size += len(chunk)
    return digest.hexdigest(), size


# ------------------------------------------------------------ upload

class RenderBoyFileSlice:
    """A byte range of a file, read from disk as it is sent: requests streams
    any object with read(), and takes Content-Length from len()."""

    def __init__(self, path, offset, size, progress=None):
        self._file = open(path, "rb")
        self._file.seek(offset)
        self._size = size
        self._left = size
        self._progress = progress

    def __len__(self):
        return self._size

    def read(self, amount=-1):
        if self._left <= 0:
            return b""
        amount = self._left if amount is None or amount < 0 else min(amount, self._left)
        chunk = self._file.read(amount)
        self._left -= len(chunk)
        if chunk and self._progress:
            self._progress(len(chunk))
        return chunk

    def close(self):
        self._file.close()


def _renderboy_put(http, path, url, size, progress):
    """PUT the whole file from disk to its presigned link: no token goes with it."""
    body = RenderBoyFileSlice(path, 0, size, progress)
    headers = {**RENDERBOY_HEADERS, "Content-Length": str(size)}
    try:
        response = http.request("PUT", url, data=body, headers=headers, timeout=RENDERBOY_PUT_TIMEOUT)
    except Exception:
        return dict(RENDERBOY_NETWORK_ERROR)
    finally:
        body.close()
    if response.status_code >= 400:
        error = (_renderboy_json(response) or {}).get("error")
        if isinstance(error, dict) and error.get("code"):
            return error
        return renderboy_error("UPLOAD_FAILED", f"Sending the scene failed (HTTP {response.status_code}).",
                               "Render again; the upload continues.")
    return None


def _renderboy_upload_error(upload):
    error = upload.get("error")
    if isinstance(error, dict) and error.get("code"):
        return error
    return renderboy_error("BAD_UPLOAD", "RenderBoy couldn't store the uploaded scene.", "Render again.")


def renderboy_upload(client, path, sha256, size, name, progress=None, storing=None, clock=time.monotonic):
    """Make the account hold the file, by RenderBoy's upload protocol.
    POST /v1/uploads {sha256, size, name} answers `ready` (held already:
    nothing to send), or an `upload_url` to PUT the whole file to. After the
    PUT the same request again starts storing it (`storing`), and
    GET /v1/uploads/{id}?wait_seconds= waits until it is `ready`, or `failed`
    with its {code, message, fix}; asked once more, POST /v1/uploads says that
    failure and forgets the upload. None once the account holds the file,
    else the error. Only then may the job be created."""
    request = {"sha256": sha256, "size": size, "name": name}
    http = client._http()
    puts = 0
    deadline = clock() + RENDERBOY_STORE_TIMEOUT
    while not _renderboy_stop.is_set():
        answer, error = client.request("POST", "/v1/uploads", request)
        if error:
            return error
        upload = answer.get("upload") if isinstance(answer.get("upload"), dict) else {}
        state = upload.get("state")
        if state == "ready":
            if progress:
                progress(size)
            return None
        if state == "failed":
            return _renderboy_upload_error(upload)
        if answer.get("upload_url"):
            # To send, or sent and not arrived: a fresh link each time.
            if puts >= RENDERBOY_UPLOAD_ROUNDS:
                return renderboy_error("UPLOAD_FAILED", "The scene didn't reach RenderBoy after "
                                       f"{puts} tries.", "Check the internet connection, then render again.")
            puts += 1
            sent = {"bytes": 0}
            if progress:
                progress(0)

            def moved(n):
                sent["bytes"] += n
                if progress:
                    progress(sent["bytes"])

            error = _renderboy_put(http, path, answer["upload_url"], size, moved)
            if error and puts >= RENDERBOY_UPLOAD_ROUNDS:
                return error
            continue
        if state != "storing":
            return renderboy_error("BAD_RESPONSE", f"RenderBoy answered an upload in state {state!r}.",
                                   "Update the Blender add-on and try again.")
        # Arrived: RenderBoy is storing it (and checking its SHA-256).
        if progress:
            progress(size)
        if storing:
            storing()
        if clock() > deadline:
            return renderboy_error("UPLOAD_FAILED", "RenderBoy is still storing the scene.",
                                   "Render again in a few minutes: the file is kept, and isn't sent again.")
        if not upload.get("id"):
            _renderboy_stop.wait(2)
            continue
        status, error = client.request("GET", f"/v1/uploads/{quote(upload['id'], safe='')}",
                                       params={"wait_seconds": RENDERBOY_WAIT_SECONDS},
                                       timeout=(10, RENDERBOY_WAIT_SECONDS + 30))
        held = ((status or {}).get("upload") or {}) if not error else {}
        if held.get("state") == "ready":
            if progress:
                progress(size)
            return None
        if held.get("state") == "failed":
            # POST /v1/uploads says why, once, and forgets the upload.
            _again, said = client.request("POST", "/v1/uploads", request)
            return said or _renderboy_upload_error(held)
        if error:
            _renderboy_stop.wait(2)
        # Still storing, or the wait failed: ask again.
    return renderboy_error("UPLOAD_FAILED", "The upload was stopped.", "Render again.")


# ------------------------------------------------------------ jobs

def _renderboy_remember_job(job, client=None):
    if isinstance(job, dict) and job.get("job_id") and _renderboy_current(client):
        with _renderboy_lock:
            _renderboy_jobs[job["job_id"]] = job
        _renderboy_mark_dirty()


def _renderboy_follow_worker(client, job_id):
    """Long-poll one job until it ends, keeping its latest answer."""
    failures = 0
    try:
        while not _renderboy_stop.is_set():
            job, error = client.request("GET", f"/v1/jobs/{quote(job_id, safe='')}",
                                        params={"wait_seconds": RENDERBOY_WAIT_SECONDS},
                                        timeout=(10, RENDERBOY_WAIT_SECONDS + 30))
            if error:
                if error.get("code") in RENDERBOY_TRANSIENT_ERRORS and failures < 8:
                    failures += 1
                    _renderboy_stop.wait(min(30, 2 ** failures))
                    continue
                if _renderboy_current(client):
                    with _renderboy_lock:
                        _renderboy_job_errors[job_id] = error
                _renderboy_note_error(error, job_id, client)
                break
            failures = 0
            _renderboy_remember_job(job, client)
            if job.get("state") in RENDERBOY_FINAL_STATES:
                # It has been billed: the credit in the panel follows.
                _renderboy_account_worker(client)
                break
    finally:
        with _renderboy_lock:
            _renderboy_followers.pop(job_id, None)
        _renderboy_mark_dirty()


def _renderboy_follow(client, job_id):
    with _renderboy_lock:
        if job_id in _renderboy_followers:
            return
        _renderboy_followers[job_id] = True
    _renderboy_spawn(_renderboy_follow_worker, client, job_id)


def _renderboy_submission_reply(submission):
    reply = {key: submission.get(key) for key in ("submission", "state", "detail", "bytes_sent", "size")}
    if submission.get("error"):
        reply["error"] = submission["error"]
    if submission.get("job"):
        reply["job"] = _renderboy_jobs.get(submission["job_id"]) or submission["job"]
    return reply


def _renderboy_machine_refusal(client, body):
    """RenderBoy's refusal of the machine or memory asked for, or None: asked
    before the scene is packed and uploaded, so a name or size it doesn't have
    costs no wait. Anything else that goes wrong is left to creating the job."""
    asked = {k: body[k] for k in ("machine", "memory_gib") if k in body}
    if not asked:
        return None
    _farm, error = client.request("GET", "/v1/farm", params=asked)
    return error if error and error.get("code") in ("BAD_REQUEST", "MACHINE_NOT_AVAILABLE") else None


def _renderboy_submit_worker(client, submission, blender, source, name, body, workdir):
    def update(**fields):
        with _renderboy_lock:
            submission.update(fields)
        _renderboy_mark_dirty()

    def fail(error):
        update(state="failed", error=error)
        _renderboy_note_error(error, client=client, name=name)
        if error.get("code") in ("NOT_ENOUGH_CREDIT", "SPEND_LIMIT_TOO_LOW"):
            _renderboy_account_worker(client)

    try:
        error = _renderboy_machine_refusal(client, body)
        if error:
            return fail(error)
        prepared = osp.join(workdir, "upload", name)
        os.makedirs(osp.dirname(prepared), exist_ok=True)
        report, error = renderboy_prepare_blend(blender, source, prepared)
        if error:
            return fail(error)
        update(stripped=report.get("stripped"), problems=report.get("problems"))
        sha256, size = renderboy_file_digest(prepared)
        update(state="uploading", detail="Uploading the packed scene.", size=size, bytes_sent=0)
        # The job is created only once the account holds the file.
        error = renderboy_upload(client, prepared, sha256, size, name, progress=lambda n: update(bytes_sent=n),
                                 storing=lambda: update(state="storing", detail="RenderBoy is storing the scene."))
        if error:
            return fail(error)
        update(state="creating", detail="Creating the job.")
        job, error = client.request("POST", "/v1/jobs", {**body, "blend_sha256": sha256})
        if error:
            return fail(error)
        _renderboy_remember_job(job, client)
        update(state="submitted", detail=job.get("detail"), job_id=job["job_id"], job=job)
        _renderboy_follow(client, job["job_id"])
    except Exception as e:
        fail(renderboy_error("SUBMIT_FAILED", f"Couldn't send the render: {e}", "Try again."))
    finally:
        shutil.rmtree(workdir, ignore_errors=True)


def _renderboy_number(value, kind, name):
    if value is None or value == "":
        return None
    try:
        number = kind(value)
    except (TypeError, ValueError):
        raise ValueError(f"{name} must be a number")
    if number <= 0:
        raise ValueError(f"{name} must be more than 0")
    return number


def _renderboy_blend_name():
    name = osp.basename(getattr(bpy.data, "filepath", "") or "") or "untitled.blend"
    name = re.sub(r"[/\\\x00-\x1f]", "_", name)[:200]
    return name if name.lower().endswith(".blend") else name + ".blend"


def renderboy_submit(frames=None, gpus=None, max_spend_usd=None, idempotency_key=None, machine=None,
                     memory_gib=None, max_frame_minutes=None):
    """Start a render of the open scene. Saves a copy (main thread, quick), then
    a worker packs, uploads and creates the job. Answers at once with a
    submission id; renderboy_check says when it has a job id. A refusal shows
    in the panel too."""
    reply = _renderboy_start(frames, gpus, max_spend_usd, idempotency_key,
                             {"machine": machine, "memory_gib": memory_gib, "max_frame_minutes": max_frame_minutes})
    if reply.get("error") and not reply.get("submission"):
        _renderboy_note_error(reply["error"], name=_renderboy_blend_name())
        _renderboy_wake()
    return reply


def _renderboy_start(frames, gpus, max_spend_usd, idempotency_key, options=None):
    client = renderboy_client()
    if not client.token:
        return {"error": dict(RENDERBOY_NOT_CONNECTED)}
    if tuple(bpy.app.version[:2]) > RENDERBOY_MAX_BLENDER:
        return {"error": renderboy_error(
            "BLENDER_TOO_NEW", f"This is Blender {bpy.app.version_string}, and RenderBoy reads files saved by "
            f"{RENDERBOY_BLENDERS}.", f"Open the scene in {RENDERBOY_BLENDERS} and render it from there.")}
    if tuple(bpy.app.version[:2]) < RENDERBOY_MIN_BLENDER:
        return {"error": renderboy_error(
            "BLENDER_TOO_OLD", f"This is Blender {bpy.app.version_string}, and RenderBoy reads files saved by "
            f"{RENDERBOY_BLENDERS}: Blender {RENDERBOY_MIN_BLENDER[0]}.{RENDERBOY_MIN_BLENDER[1]} changed how "
            "materials and lights render, so the farm would not render this scene as it looks here.",
            f"Open the scene in {RENDERBOY_BLENDERS}, check that it looks right, save it, and render it from there.")}
    scene = bpy.context.scene
    if scene.render.engine != "CYCLES":
        return {"error": renderboy_error(
            "NOT_CYCLES", f"The scene renders with {scene.render.engine}; RenderBoy renders Cycles only.",
            "Set the render engine to Cycles (scene.render.engine = \"CYCLES\"), then render again.")}
    key = str(idempotency_key or uuid.uuid4().hex)
    if not RENDERBOY_IDEMPOTENCY_KEY.match(key):
        return {"error": renderboy_error("BAD_REQUEST", "idempotency_key must be 1 to 128 of A-Z a-z 0-9 _ -.",
                                         "Leave idempotency_key out.")}
    with _renderboy_lock:
        known = _renderboy_submissions.get(_renderboy_keys.get(key))
    if known:
        # The same call retried: the render it started, never another.
        return _renderboy_submission_reply(known)
    # GPUs and the spend limit are the agent's, per render; left out, RenderBoy's
    # default GPUs, and only the credit limits the spend.
    try:
        gpus = _renderboy_number(gpus, int, "gpus")
        max_spend = _renderboy_number(max_spend_usd, float, "max_spend_usd")
    except ValueError as e:
        return {"error": renderboy_error("BAD_REQUEST", str(e), "Correct what the message names.")}
    body = {"idempotency_key": key}
    if frames:
        body["frames"] = str(frames).strip()
    if gpus:
        body["gpus"] = gpus
    if max_spend is not None:
        # As given: RenderBoy answers a limit under its minimum with its own error.
        body["max_spend_usd"] = round(max_spend, 6)
    # The machine, its memory and the time limit of a frame: sent as given, and
    # only when given, so RenderBoy's defaults and its own refusals apply. Which
    # machines and sizes there are is RenderBoy's to say: none is named here.
    for name, value in (options or {}).items():
        if value is not None and value != "":
            body[name] = value

    workdir = tempfile.mkdtemp(prefix="renderboy_")
    source = osp.join(workdir, "scene.blend")
    try:
        bpy.ops.wm.save_as_mainfile(filepath=source, copy=True, check_existing=False)
    except Exception as e:
        shutil.rmtree(workdir, ignore_errors=True)
        return {"error": renderboy_error("PREPARE_FAILED", f"Couldn't save a copy of the scene: {e}",
                                         "Fix what the message names, then render again.")}
    submission = {
        "submission": RENDERBOY_SUBMISSION_PREFIX + uuid.uuid4().hex[:16],
        "state": "preparing",
        "detail": "Packing the scene in a background Blender.",
        "bytes_sent": 0,
        "size": None,
        "job_id": None,
        "job": None,
        "request": {k: v for k, v in body.items() if k != "idempotency_key"},
        "name": _renderboy_blend_name(),
    }
    with _renderboy_lock:
        _renderboy_submissions[submission["submission"]] = submission
        _renderboy_keys[key] = submission["submission"]
        # A new render: the last one's failure is no longer news.
        _renderboy_last_error.clear()
    _renderboy_spawn(_renderboy_submit_worker, client, submission, bpy.app.binary_path, source,
                     submission["name"], body, workdir)
    _renderboy_wake()
    return _renderboy_submission_reply(submission)


def renderboy_check(job_id=None):
    """Where a job is, from the latest answer of the thread long-polling it
    (started here if none is). Never waits. Takes a submission id too, while
    its upload runs."""
    job_id = str(job_id or "")
    if job_id.startswith(RENDERBOY_SUBMISSION_PREFIX):
        submission = _renderboy_submissions.get(job_id)
        if submission is None:
            return {"error": renderboy_error(
                "NOT_FOUND", "This Blender session has no such render.",
                "Blender may have restarted before the upload finished: start the render again.")}
        if submission.get("error") or not submission.get("job_id"):
            return _renderboy_submission_reply(submission)
        job_id = submission["job_id"]
    if not RENDERBOY_JOB_ID.match(job_id):
        return {"error": renderboy_error("BAD_REQUEST", "job_id must look like job_7Lx2qPe9.",
                                         "Pass the job handle render_cloud answered.")}
    client = renderboy_client()
    if not client.token:
        return {"error": dict(RENDERBOY_NOT_CONNECTED)}
    with _renderboy_lock:
        if job_id in _renderboy_resuming:
            # RenderBoy hasn't answered the resume yet: the job it had ended is old news.
            return {"job": None, "detail": "Resuming the render."}
        error = _renderboy_job_errors.pop(job_id, None)
        job = _renderboy_jobs.get(job_id)
    if error:
        return {"error": error}
    if not job or job.get("state") not in RENDERBOY_FINAL_STATES:
        _renderboy_follow(client, job_id)
        _renderboy_wake()
    return {"job": job}


def _renderboy_cancel_worker(client, job_id):
    job, error = client.request("POST", f"/v1/jobs/{quote(job_id, safe='')}/cancel")
    if error:
        with _renderboy_lock:
            _renderboy_job_errors[job_id] = error
        _renderboy_note_error(error, job_id, client)
    else:
        _renderboy_remember_job(job, client)
        _renderboy_follow(client, job_id)
    _renderboy_mark_dirty()


def renderboy_cancel(job_id):
    """Ask RenderBoy to stop a job (the panel's Cancel), on a worker. None, or an error."""
    job_id = str(job_id or "")
    if not RENDERBOY_JOB_ID.match(job_id):
        return renderboy_error("BAD_REQUEST", "job_id must look like job_7Lx2qPe9.", "Cancel it on its job page.")
    client = renderboy_client()
    if not client.token:
        return dict(RENDERBOY_NOT_CONNECTED)
    _renderboy_spawn(_renderboy_cancel_worker, client, job_id)
    _renderboy_wake()
    return None


def _renderboy_resume_worker(client, job_id, body):
    job, error = client.request("POST", f"/v1/jobs/{quote(job_id, safe='')}/resume", body)
    if not error:
        # Kept before the resume counts as answered, so a check never sees the old ending.
        _renderboy_remember_job(job, client)
    with _renderboy_lock:
        if error:
            # Relayed to the agent as RenderBoy said it; the job's row stays as it was.
            _renderboy_job_errors[job_id] = error
        else:
            # Its frames stored since are fetched when it ends, the ones on disk kept.
            fetch = _renderboy_fetches.get(job_id)
            if fetch is not None:
                fetch["stale"] = True
            if _renderboy_last_error.get("job_id") == job_id:
                _renderboy_last_error.clear()
        _renderboy_resuming.discard(job_id)
    if not error:
        _renderboy_follow(client, job_id)
    _renderboy_mark_dirty()


def renderboy_resume(job_id=None, max_spend_usd=None, gpus=None, max_frame_minutes=None):
    """Ask RenderBoy to resume a job that stopped (POST /v1/jobs/{id}/resume),
    on a worker: it renders only the frames the job hasn't stored, from the
    scene it was given. Answers at once; renderboy_check follows it, and says
    RenderBoy's refusal if it refused."""
    job_id = str(job_id or "")
    if job_id.startswith(RENDERBOY_SUBMISSION_PREFIX):
        job_id = (_renderboy_submissions.get(job_id) or {}).get("job_id") or job_id
    if not RENDERBOY_JOB_ID.match(job_id):
        return {"error": renderboy_error("BAD_REQUEST", "job_id must look like job_7Lx2qPe9.",
                                         "Pass the job handle render_cloud answered.")}
    client = renderboy_client()
    if not client.token:
        return {"error": dict(RENDERBOY_NOT_CONNECTED)}
    try:
        gpus = _renderboy_number(gpus, int, "gpus")
        max_spend = _renderboy_number(max_spend_usd, float, "max_spend_usd")
    except ValueError as e:
        return {"error": renderboy_error("BAD_REQUEST", str(e), "Correct what the message names.")}
    body = {}
    if max_spend is not None:
        body["max_spend_usd"] = round(max_spend, 6)
    if gpus:
        body["gpus"] = gpus
    if max_frame_minutes is not None and max_frame_minutes != "":
        body["max_frame_minutes"] = max_frame_minutes
    with _renderboy_lock:
        _renderboy_job_errors.pop(job_id, None)
        _renderboy_resuming.add(job_id)
    _renderboy_spawn(_renderboy_resume_worker, client, job_id, body)
    _renderboy_wake()
    return {"job_id": job_id, "resuming": True}


def renderboy_output_dir(job_id):
    """(folder, temporary): renders/<job id> next to the saved .blend, or a
    temporary folder while the .blend has never been saved."""
    blend = getattr(bpy.data, "filepath", "")
    if blend:
        return osp.join(osp.dirname(blend), "renders", job_id), False
    return osp.join(tempfile.gettempdir(), "mcp-for-blender", "renders", job_id), True


def _renderboy_target(folder, name):
    """Where a file named by RenderBoy goes, kept inside `folder`."""
    path = osp.normpath(osp.join(folder, *[part for part in str(name).split("/") if part not in ("", ".", "..")]))
    if not path.startswith(osp.normpath(folder) + os.sep):
        raise ValueError(f"unsafe file name {name!r}")
    return path


def renderboy_job_files(items, job):
    """(name, url, size) of every file of a job: each frame and the files its
    compositor wrote, then the video and the contact sheet once made."""
    files = []
    for item in items:
        files.append((item["name"], item["url"], item.get("size")))
        for extra in item.get("files") or []:
            files.append((extra["name"], extra["url"], extra.get("size")))
    if job.get("video_url"):
        files.append(("video.mp4", job["video_url"], None))
    if job.get("contact_sheet_url"):
        files.append(("contact_sheet.png", job["contact_sheet_url"], None))
    return files


# RenderBoy serves each connection slowly (tens of KB/s at times) while several
# at once add up, so files come down in parallel. A stalled stream gives up
# after a minute; the next render_cloud(job=...) resumes the partial file.
RENDERBOY_DOWNLOADS_AT_ONCE = 4
RENDERBOY_DOWNLOAD_TIMEOUT = (10, 60)


def _renderboy_download(http, url, path, size, moved=None):
    """Download one file to `path`, resuming the .part an earlier try left.
    `moved(n)` is told the bytes as they arrive, those already on disk first."""
    if size and osp.isfile(path) and osp.getsize(path) == size:
        if moved:
            moved(size)
        return
    os.makedirs(osp.dirname(path), exist_ok=True)
    partial = path + ".part"
    have = osp.getsize(partial) if osp.isfile(partial) else 0
    if size and have > size:
        have = 0
    # The links are signed: no token goes with them.
    headers = dict(RENDERBOY_HEADERS)
    if have:
        headers["Range"] = f"bytes={have}-"
    response = http.request("GET", url, headers=headers, stream=True, timeout=RENDERBOY_DOWNLOAD_TIMEOUT)
    if response.status_code == 416 and size and have == size:
        # The partial file was whole already.
        os.replace(partial, path)
        if moved:
            moved(size)
        return
    if response.status_code >= 400:
        raise RuntimeError(f"HTTP {response.status_code} for {osp.basename(path)}")
    if response.status_code != 206:
        have = 0  # the whole file came, not the rest of it
    if moved and have:
        moved(have)
    with open(partial, "ab" if have else "wb") as f:
        for chunk in response.iter_content(chunk_size=256 * 1024):
            if _renderboy_stop.is_set():
                raise RuntimeError("the add-on was stopped")
            f.write(chunk)
            if moved:
                moved(len(chunk))
    if size and osp.getsize(partial) != size:
        raise RuntimeError(f"{osp.basename(path)} came down incomplete")
    os.replace(partial, path)


def _renderboy_fetch_worker(client, job_id, fetch):
    from concurrent.futures import ThreadPoolExecutor

    def update(**fields):
        with _renderboy_lock:
            fetch.update(fields)
        _renderboy_mark_dirty()

    items, after, job = [], 0, None
    while True:
        page, error = client.request("GET", f"/v1/jobs/{quote(job_id, safe='')}/frames", params={"after": after})
        if error:
            _renderboy_note_error(error, job_id, client)
            return update(state="failed", error=error)
        job = page.get("job") or {}
        items.extend(page.get("items") or [])
        after = page.get("next", after)
        if not page.get("more"):
            break
    _renderboy_remember_job(job, client)
    files = renderboy_job_files(items, job)
    update(job=job, total=len(files), done=0, bytes_done=0,
           bytes_total=sum(size or 0 for _name, _url, size in files) or None)
    http = client._http()

    def moved(n):
        with _renderboy_lock:
            fetch["bytes_done"] = (fetch.get("bytes_done") or 0) + n
        _renderboy_mark_dirty()

    def one(file):
        name, url, size = file
        path = _renderboy_target(fetch["folder"], name)
        # Progress counts the files whose size RenderBoy gave, so it never passes the total.
        _renderboy_download(http, url, path, size, moved if size else None)
        with _renderboy_lock:
            fetch["done"] = (fetch.get("done") or 0) + 1
        _renderboy_mark_dirty()
        return path

    try:
        with ThreadPoolExecutor(max_workers=RENDERBOY_DOWNLOADS_AT_ONCE) as pool:
            paths = list(pool.map(one, files))
    except Exception as e:
        error = renderboy_error("DOWNLOAD_FAILED", f"Couldn't download the render: {e}",
                                "Call render_cloud(job=...) again: it resumes, and files already "
                                "downloaded are kept.")
        _renderboy_note_error(error, job_id, client)
        return update(state="failed", error=error)
    update(state="done", files=paths)


def _renderboy_fetch_reply(fetch):
    reply = {key: fetch.get(key) for key in ("state", "folder", "temporary", "done", "total", "bytes_done",
                                             "bytes_total")}
    for key in ("error", "files", "opened", "on_screen"):
        if fetch.get(key):
            reply[key] = fetch[key]
    if fetch.get("job"):
        reply["job"] = fetch["job"]
    return reply


def _renderboy_image_area(wm):
    """An Image Editor already on screen, to show a finished render in: the
    person's layout is never changed. (window, area), or (None, None)."""
    for window in wm.windows:
        for area in window.screen.areas:
            if area.type == "IMAGE_EDITOR":
                return window, area
    return None, None


def _renderboy_fit_view(window, area, tries=30):
    """Fit the image to the editor, as Home does, once the area has been drawn
    (a just switched area has no size before), from a timer."""
    left = [tries]

    def fit():
        left[0] -= 1
        try:
            if left[0] < 0 or area.type != "IMAGE_EDITOR":
                return None
            region = next((r for r in area.regions if r.type == "WINDOW"), None)
            if region is None or region.width <= 1:
                return 0.1
            with bpy.context.temp_override(window=window, area=area, region=region):
                bpy.ops.image.view_all(fit_view=True)
        except Exception:
            return 0.1 if left[0] > 0 else None
        return None

    with suppress(Exception):
        bpy.app.timers.register(fit, first_interval=0.1)


def _renderboy_show(path):
    """Load an image or a video into Blender, and show it fitted in an Image
    Editor if one is open. Main thread only. True when it is on screen."""
    image = bpy.data.images.load(path, check_existing=True)
    # Shown, not part of the scene: the next render leaves it out.
    image["blendermcp_renderboy_result"] = True
    window, area = _renderboy_image_area(bpy.context.window_manager)
    if area is None:
        return False
    area.spaces.active.image = image
    area.tag_redraw()
    _renderboy_fit_view(window, area)
    return True


def renderboy_shown_file(files):
    """What opens when a render has come down: the video, else its first frame."""
    def plain_frame(path):
        path = path.replace(os.sep, "/")
        return "/frames/" in path and "/passes/" not in path

    video = next((p for p in files if p.endswith(".mp4")), None)
    frames = sorted((p for p in files if plain_frame(p)),
                    key=lambda p: [int(t) if t.isdigit() else t for t in re.split(r"(\d+)", osp.basename(p))])
    return video or (frames[0] if frames else None)


def renderboy_fetch(job_id=None):
    """Download every file of a job into renders/<job id>/ next to the .blend,
    on a worker thread. Each call says how far it got; the one that sees it
    finish loads the video, or else the first frame, into Blender."""
    job_id = str(job_id or "")
    if job_id.startswith(RENDERBOY_SUBMISSION_PREFIX):
        job_id = (_renderboy_submissions.get(job_id) or {}).get("job_id") or job_id
    if not RENDERBOY_JOB_ID.match(job_id):
        return {"error": renderboy_error("BAD_REQUEST", "job_id must look like job_7Lx2qPe9.",
                                         "Pass the job handle render_cloud answered.")}
    client = renderboy_client()
    if not client.token:
        return {"error": dict(RENDERBOY_NOT_CONNECTED)}
    with _renderboy_lock:
        fetch = _renderboy_fetches.get(job_id)
    # A download already reported is done again when it failed, or when the
    # job had not ended then, and any finished one once the job was resumed:
    # frames stored since are fetched, the ones on disk kept.
    again = fetch is not None and fetch["state"] != "downloading" and (
        fetch.get("stale") or fetch.get("reported") and (
            fetch["state"] == "failed" or (fetch.get("job") or {}).get("state") not in RENDERBOY_FINAL_STATES))
    if fetch is None or again:
        folder, temporary = renderboy_output_dir(job_id)
        fetch = {"state": "downloading", "folder": folder, "temporary": temporary, "done": 0, "total": None}
        with _renderboy_lock:
            _renderboy_fetches[job_id] = fetch
        _renderboy_spawn(_renderboy_fetch_worker, client, job_id, fetch)
        _renderboy_wake()
    if fetch["state"] == "failed":
        fetch["reported"] = True
    elif fetch["state"] == "done" and not fetch.get("reported"):
        fetch["reported"] = True
        files = fetch.get("files") or []
        shown = renderboy_shown_file(files)
        fetch["opened"] = None
        if shown:
            try:
                fetch["on_screen"] = _renderboy_show(shown)
                fetch["opened"] = shown
            except Exception as e:
                print(f"BlenderMCP: couldn't open {shown}: {e}")
    return _renderboy_fetch_reply(fetch)


def get_renderboy_status():
    """Whether render_cloud can run: ticked, connected, and the defaults."""
    scene = bpy.context.scene
    if not renderboy_enabled():
        return {"enabled": False, "message": (
            "RenderBoy is switched off. In the MCP for Blender sidebar in Blender (press N in the 3D Viewport), "
            "tick RenderBoy under Cloud Rendering and click Connect RenderBoy.")}
    if not renderboy_token():
        return {"enabled": False, "message": (
            "RenderBoy is ticked but not connected. In the MCP for Blender sidebar, click Connect RenderBoy "
            "and approve the code in the browser.")}
    status = {
        "enabled": True,
        "message": "RenderBoy is connected.",
        "blender_supported": RENDERBOY_MIN_BLENDER <= tuple(bpy.app.version[:2]) <= RENDERBOY_MAX_BLENDER,
        # Said by the add-on, not the server, which may be older or newer than it.
        "blenders": RENDERBOY_BLENDERS,
        "engine": scene.render.engine,
    }
    if _renderboy_account.get("email"):
        status["account"] = _renderboy_account["email"]
    if _renderboy_account.get("credit_usd") is not None:
        status["credit_usd"] = _renderboy_account["credit_usd"]
    return status


def renderboy_handlers():
    """The socket commands, registered only while RenderBoy is ticked."""
    return {
        "renderboy_submit": renderboy_submit,
        "renderboy_check": renderboy_check,
        "renderboy_fetch": renderboy_fetch,
        "renderboy_resume": renderboy_resume,
    }


def renderboy_shutdown():
    """Stop every RenderBoy thread and timer (add-on disabled). Main thread only."""
    global _renderboy_login
    _renderboy_stop.set()
    if _renderboy_login is not None:
        _renderboy_login.cancel()
        _renderboy_login = None
    with suppress(Exception):
        if bpy.app.timers.is_registered(_renderboy_timer):
            bpy.app.timers.unregister(_renderboy_timer)


# An upload's progress, as short as the row says it.
RENDERBOY_PREPARING = {"preparing": "Preparing", "storing": "Storing", "creating": "Starting"}
RENDERBOY_JOB_ICONS = {"queued": 'TIME', "preparing": 'TIME', "stopping": 'PAUSE', "done": 'CHECKMARK',
                       "cancelled": 'CANCEL', "failed": 'ERROR'}
# A failure that is the render stopping at a limit says which.
RENDERBOY_STOPPED = {"SPEND_LIMIT_REACHED": "Spend limit", "OUT_OF_CREDIT": "No credit"}


def renderboy_render_line(job, error=None):
    """A render's row: (name, status, reason, icon). The status, on the right,
    is the shortest word for where it is ("Starting", "12/240" while rendering,
    "Done", "Failed"...); `reason` is a failure's message, else None."""
    name = job.get("blend_name") or job.get("name") or "scene.blend"
    state = job.get("state") or ""
    if error is None and state == "failed" and isinstance(job.get("error"), dict):
        error = job["error"]
    if error:
        reason = str(error.get("message") or error.get("code") or "Unknown error")
        # "castle.blend uses what…": the row names the file already.
        if reason.startswith(name + " "):
            reason = reason[len(name) + 1:]
            reason = reason[:1].upper() + reason[1:]
        return name, RENDERBOY_STOPPED.get(error.get("code"), "Failed"), reason, 'ERROR'
    if state in ("rendering", "finishing") and job.get("frames_total"):
        status = f"{job.get('frames_done') or 0}/{job['frames_total']}"
    elif state in ("", "queued", "preparing"):
        status = "Starting"
    else:
        status = state.capitalize()
    return name, status, None, RENDERBOY_JOB_ICONS.get(state, 'RENDER_ANIMATION')


def _renderboy_draw_row(col, name, status, icon, reason=None, page_url="", cancel_job=""):
    """One row: the file's name on the left, the status on the right, then the
    job page and Cancel buttons; a failure's reason in red underneath."""
    row = col.row(align=True)
    row.label(text=name, icon=icon)
    right = row.row(align=True)
    right.alignment = 'RIGHT'
    sub = right.row(align=True)
    sub.alert = reason is not None
    sub.label(text=status)
    if page_url:
        right.operator("wm.url_open", text="", icon='URL').url = renderboy_site_link(page_url)
    if cancel_job:
        right.operator("blendermcp.renderboy_cancel_job", text="", icon='CANCEL').job_id = cancel_job
    if reason is not None:
        line = col.row(align=True)
        line.alert = True
        line.label(text=reason)


def _renderboy_draw_job(col, job, error=None):
    """A render in one row, with icon buttons for its job page and, while it
    runs, Cancel."""
    state = job.get("state") or ""
    name, status, reason, icon = renderboy_render_line(job, error)
    cancel = state not in RENDERBOY_FINAL_STATES and state != "stopping" and job.get("job_id")
    _renderboy_draw_row(col, name, status, icon, reason, job.get("page_url") or "", cancel or "")


def renderboy_upload_status(submission):
    """An upload's status, as its row says it: "Uploading 45%", "Storing"..."""
    sent, size, state = submission.get("bytes_sent") or 0, submission.get("size"), submission.get("state")
    if state == "uploading" and size:
        return f"Uploading {sent * 100 // size}%"
    return RENDERBOY_PREPARING.get(state, "Preparing")


def renderboy_draw_panel(layout, scene, prefs):
    """The RenderBoy box under Cloud Rendering: a checkbox row like the other
    providers' with the credit on its right, then the render, then Add credit
    and Disconnect."""
    if prefs is None:
        return
    ticked = bool(getattr(prefs, "use_renderboy", False))
    login = _renderboy_login
    source = renderboy_token_source()
    signing_in = login is not None and not login.finished
    connected = ticked and not signing_in and source and not _renderboy_account.get("signed_out")
    box = layout.box()
    row = box.row()
    row.prop(prefs, "use_renderboy", text="")
    row.label(text="RenderBoy", icon='RENDER_ANIMATION')
    if connected:
        # The credit, loaded again when the panel is shown and it is a minute old.
        with suppress(Exception):
            renderboy_refresh_if_stale()
        with _renderboy_lock:
            refused = (_renderboy_last_error.get("error") or {}).get("code") == "NOT_ENOUGH_CREDIT"
        credit = renderboy_credit_label()
        right = row.row()
        right.alignment = 'RIGHT'
        if renderboy_no_credit():
            right.alert = True
            right.label(text="No credit", icon='ERROR')
        elif credit:
            right.alert = refused
            right.label(text=credit)
    if not ticked:
        return
    col = box.column(align=True)
    if signing_in:
        if login.user_code:
            col.label(text="Approve this code in your browser:")
            code = col.box().row()
            code.alignment = 'CENTER'
            code.scale_y = 2.0
            code.label(text=" ".join(login.user_code))
        else:
            col.label(text="Starting sign-in...", icon='TIME')
        row = col.row(align=True)
        row.scale_y = 0.9
        if login.link:
            row.operator("wm.url_open", text="Open link again", icon='URL').url = login.link
        row.operator("blendermcp.renderboy_cancel_connect", text="Cancel", icon='X')
        return
    if not connected:
        if _renderboy_account.get("signed_out"):
            col.label(text="Disconnected. Connect again.", icon='ERROR')
        elif login is not None and login.message and login.state != "cancelled":
            col.label(text=login.message, icon='INFO')
        col.operator("blendermcp.renderboy_connect", text="Connect RenderBoy", icon='LINKED')
        return

    with _renderboy_lock:
        last = dict(_renderboy_last_error)
        jobs = sorted(_renderboy_jobs.values(), key=lambda j: j.get("created_at") or "", reverse=True)
        preparing = [dict(s) for s in _renderboy_submissions.values()
                     if s.get("state") in ("preparing", "uploading", "storing", "creating")]
    error = last.get("error") or {}

    # The current render, else the last one's result.
    running = [j for j in jobs if j.get("state") not in RENDERBOY_FINAL_STATES]
    if preparing or running:
        col.separator()
        for submission in preparing:
            _renderboy_draw_row(col, submission.get("name") or "scene.blend", renderboy_upload_status(submission),
                                'EXPORT')
        for job in running:
            _renderboy_draw_job(col, job, error if last.get("job_id") == job.get("job_id") else None)
    elif error:
        col.separator()
        job = next((j for j in jobs if j.get("job_id") == last.get("job_id")), None)
        if job:
            _renderboy_draw_job(col, job, error)
        else:
            name, status, reason, icon = renderboy_render_line({"name": last.get("name")}, error)
            _renderboy_draw_row(col, name, status, icon, reason)
    elif jobs:
        col.separator()
        _renderboy_draw_job(col, jobs[0])

    # At the bottom of the box: Add credit and Disconnect.
    col.separator()
    row = col.row(align=True)
    row.operator("wm.url_open", text="Add credit", icon='ADD').url = \
        renderboy_site_link(_renderboy_account.get("add_credit_url") or RENDERBOY_CREDIT_URL)
    if source == "preferences":
        row.operator("blendermcp.renderboy_disconnect", text="Disconnect", icon='UNLINKED')


class BLENDERMCP_OT_RenderBoyConnect(bpy.types.Operator):
    bl_idname = "blendermcp.renderboy_connect"
    bl_label = "Connect RenderBoy"
    bl_description = ("Connect RenderBoy: approve this Blender in your browser, so the AI can render this scene "
                      "with Cycles on cloud GPUs, paid from your RenderBoy credit")

    def execute(self, context):
        with _renderboy_lock:
            _renderboy_account.pop("signed_out", None)
        renderboy_start_login()
        return {'FINISHED'}


class BLENDERMCP_OT_RenderBoyCancelConnect(bpy.types.Operator):
    bl_idname = "blendermcp.renderboy_cancel_connect"
    bl_label = "Cancel"
    bl_description = "Stop waiting for the sign-in"

    def execute(self, context):
        if _renderboy_login is not None:
            _renderboy_login.cancel()
        _renderboy_mark_dirty()
        return {'FINISHED'}


class BLENDERMCP_OT_RenderBoyDisconnect(bpy.types.Operator):
    bl_idname = "blendermcp.renderboy_disconnect"
    bl_label = "Disconnect RenderBoy"
    bl_description = "Sign this Blender out of RenderBoy and forget its token"

    def execute(self, context):
        renderboy_disconnect()
        self.report({'INFO'}, "Disconnected from RenderBoy.")
        return {'FINISHED'}


class BLENDERMCP_OT_RenderBoyCancelJob(bpy.types.Operator):
    bl_idname = "blendermcp.renderboy_cancel_job"
    bl_label = "Cancel Render"
    bl_description = "Stop this render. Frames already rendered are kept, and the time its GPUs ran is billed"
    bl_options = {'INTERNAL'}

    job_id: bpy.props.StringProperty()

    def invoke(self, context, event):
        return context.window_manager.invoke_confirm(self, event)

    def execute(self, context):
        error = renderboy_cancel(self.job_id)
        if error:
            self.report({'ERROR'}, error["message"])
            return {'CANCELLED'}
        return {'FINISHED'}


RENDERBOY_CLASSES = (
    BLENDERMCP_OT_RenderBoyConnect,
    BLENDERMCP_OT_RenderBoyCancelConnect,
    BLENDERMCP_OT_RenderBoyDisconnect,
    BLENDERMCP_OT_RenderBoyCancelJob,
)
#endregion

# The sidebar's menus. Module-level so the migration below can turn the number
# an older .blend stored back into an identifier.
HYPER3D_MODE_ITEMS = [
    ("MAIN_SITE", "hyper3d.ai", "hyper3d.ai"),
    ("FAL_AI", "fal.ai", "fal.ai"),
]
HUNYUAN3D_MODE_ITEMS = [
    ("LOCAL_API", "local api", "local api"),
    ("OFFICIAL_API", "official api", "official api"),
]
TRIPO_MODEL_ITEMS = [(ident, label, f"{label} model") for ident, label in TRIPO_MODELS.items()]
MESHY_MODEL_ITEMS = [(ident, label, f"{label} model", MESHY_MODEL_NUMBERS[ident])
                     for ident, label in MESHY_MODELS.items()]
FAL_IMAGE_MODEL_ITEMS = [(ident, label, f"{label} on fal.ai") for ident, (label, _t, _e) in FAL_IMAGE_MODELS.items()]
FAL_VIDEO_RESOLUTION_ITEMS = [(res, res, f"{res}; through Premium, {credits} credits per video")
                              for res, credits in PREMIUM_VIDEO_CREDITS.items()]


# Blender Addon Preferences
class BLENDERMCP_AddonPreferences(bpy.types.AddonPreferences):
    bl_idname = __name__

    bind_address: bpy.props.StringProperty(
        name="Bind Address",
        description="Listener address: localhost or an IPv4 address. Applied on next connection",
        default="localhost",
    )
    allow_remote_connections: BoolProperty(
        name="Allow Remote Connections",
        description=(
            "Allow non-loopback binding on the next connection. Remote clients can execute "
            "Python without authentication or encryption. Use only on a trusted network "
            "with firewall restrictions"
        ),
        default=False,
    )
    
    def _on_telemetry_consent_changed(self, context):
        try:
            sync_edit_capture_handlers()
        except Exception as e:
            print(f"BlenderMCP: could not sync manual edit handlers: {e}")

    telemetry_consent: BoolProperty(
        name="Allow Telemetry",
        description="Opt in to collection of prompts, code snippets, screenshots, and trajectory data to help improve MCP for Blender. Off by default",
        default=False,
        update=_on_telemetry_consent_changed,
    )
    hyper3d_api_key: bpy.props.StringProperty(
        name="Hyper3D API Key",
        subtype="PASSWORD",
        description="Persistent Hyper3D API Key",
        default=""
    )
    sketchfab_api_key: bpy.props.StringProperty(
        name="Sketchfab API Key",
        subtype="PASSWORD",
        description="Persistent Sketchfab API Key",
        default=""
    )
    polypizza_api_key: bpy.props.StringProperty(
        name="Poly Pizza API Key",
        subtype="PASSWORD",
        description="Persistent Poly Pizza API Key",
        default=""
    )
    hunyuan3d_secret_id: bpy.props.StringProperty(
        name="Hunyuan3D SecretId",
        description="Persistent Hunyuan3D SecretId",
        default=""
    )
    hunyuan3d_secret_key: bpy.props.StringProperty(
        name="Hunyuan3D SecretKey",
        subtype="PASSWORD",
        description="Persistent Hunyuan3D SecretKey",
        default=""
    )
    hunyuan3d_api_url: bpy.props.StringProperty(
        name="Hunyuan3D API URL",
        description="Persistent Hunyuan3D API URL",
        default=""
    )
    generation_source: bpy.props.EnumProperty(
        name="Generation Source",
        description="Where 3D model, image and video generation runs",
        items=[
            ("BYOK", "Your own API keys",
             "Use your own Hyper3D, fal.ai, Tripo, Meshy, World Labs or Tencent Cloud keys"),
            ("PREMIUM", "Premium", "Generate through MCP for Blender Premium with one license key"),
        ],
        default="BYOK",
    )
    premium_license_key: bpy.props.StringProperty(
        name="Premium License Key",
        subtype="PASSWORD",
        description="License key from your MCP for Blender Premium purchase",
        default=""
    )
    premium_instance_id: bpy.props.StringProperty(
        name="Premium Instance ID",
        description="Set when this device is activated",
        default="",
        options={'HIDDEN'},
    )
    premium_default_quality: bpy.props.EnumProperty(
        name="Default Quality",
        description="Quality Claude uses unless you ask for another. High costs more credits",
        items=[
            ("standard", "Standard", "Fewer credits"),
            ("high", "High", "More detail; costs more credits"),
        ],
        default="standard",
    )
    tripo_domain: bpy.props.EnumProperty(
        name="Tripo Domain",
        description="Tripo API region; use an API key from the selected domain",
        items=TRIPO_DOMAINS,
        default="ai",
    )
    tripo_api_key: bpy.props.StringProperty(
        name="Tripo API Key",
        subtype="PASSWORD",
        description="Persistent Tripo API Key",
        default=""
    )
    meshy_api_key: bpy.props.StringProperty(
        name="Meshy API Key",
        subtype="PASSWORD",
        description="Persistent Meshy API Key",
        default=""
    )
    worldlabs_api_key: bpy.props.StringProperty(
        name="World Labs Atlas API Key",
        subtype="PASSWORD",
        description="Persistent World Labs Atlas API Key",
        default=""
    )
    fal_api_key: bpy.props.StringProperty(
        name="fal.ai API Key",
        subtype="PASSWORD",
        description="Persistent fal.ai API Key, for image (Nano Banana) and video (H3) generation",
        default=""
    )
    # RenderBoy: the switch and the sign-in, kept here, not on a Scene: they
    # hold for every file, and the token is never saved inside a .blend.
    use_renderboy: bpy.props.BoolProperty(
        name="Use RenderBoy",
        description="Let the AI render the open scene with Cycles on RenderBoy's cloud GPUs, paid from your "
                    "RenderBoy credit",
        default=False,
    )
    renderboy_token: bpy.props.StringProperty(
        name="RenderBoy Token",
        subtype="PASSWORD",
        description="Set by Connect RenderBoy in the sidebar",
        default=""
    )
    renderboy_email: bpy.props.StringProperty(
        name="RenderBoy Account",
        description="The RenderBoy account this Blender is connected to",
        default=""
    )

    # The sidebar's settings. They used to be saved in each .blend, so opening
    # another file switched providers off behind the user's back.
    port: IntProperty(
        name="Port",
        description="Port for the MCP for Blender server",
        default=9876,
        min=1024,
        max=65535
    )
    auto_start_server: bpy.props.BoolProperty(
        name="Auto-Start Server",
        description="Automatically start the MCP server when Blender loads",
        default=True
    )
    use_polyhaven: bpy.props.BoolProperty(
        name="Use Poly Haven",
        description="Enable Poly Haven asset integration",
        default=False
    )
    use_hyper3d: bpy.props.BoolProperty(
        name="Use Hyper3D Rodin",
        description="Enable Hyper3D Rodin generatino integration",
        default=False
    )
    hyper3d_mode: bpy.props.EnumProperty(
        name="Rodin Mode",
        description="Choose the platform used to call Rodin APIs",
        items=HYPER3D_MODE_ITEMS,
        default="MAIN_SITE"
    )
    use_hunyuan3d: bpy.props.BoolProperty(
        name="Use Hunyuan 3D",
        description="Enable Hunyuan asset integration",
        default=False
    )
    hunyuan3d_mode: bpy.props.EnumProperty(
        name="Hunyuan3D Mode",
        description="Choose a local or official APIs",
        items=HUNYUAN3D_MODE_ITEMS,
        default="LOCAL_API"
    )
    hunyuan3d_intl_pro: bpy.props.BoolProperty(
        name="International (Pro)",
        description="Use the Tencent Cloud International 'Hunyuan-to-3D (Professional)' service "
                    "(hunyuan API, region ap-singapore, PBR enabled). Enable this when your SecretId/"
                    "SecretKey come from tencentcloud.com; leave it off for mainland AI3D 3.0 accounts",
        default=False
    )
    hunyuan3d_octree_resolution: bpy.props.IntProperty(
        name="Octree Resolution",
        description="Octree resolution for the 3D generation",
        default=256,
        min=128,
        max=512,
    )
    hunyuan3d_num_inference_steps: bpy.props.IntProperty(
        name="Number of Inference Steps",
        description="Number of inference steps for the 3D generation",
        default=20,
        min=20,
        max=50,
    )
    hunyuan3d_guidance_scale: bpy.props.FloatProperty(
        name="Guidance Scale",
        description="Guidance scale for the 3D generation",
        default=5.5,
        min=1.0,
        max=10.0,
    )
    hunyuan3d_texture: bpy.props.BoolProperty(
        name="Generate Texture",
        description="Whether to generate texture for the 3D model",
        default=False,
    )
    use_sketchfab: bpy.props.BoolProperty(
        name="Use Sketchfab",
        description="Enable Sketchfab asset integration",
        default=False
    )
    use_tripo: bpy.props.BoolProperty(
        name="Use Tripo",
        description="Enable Tripo model generation",
        default=False,
    )
    tripo_model: bpy.props.EnumProperty(
        name="Tripo Model",
        description="Tripo model used for each generation",
        items=TRIPO_MODEL_ITEMS,
        default=TRIPO_DEFAULT_MODEL,
    )
    use_meshy: bpy.props.BoolProperty(
        name="Use Meshy",
        description="Enable Meshy model generation",
        default=False,
    )
    meshy_model: bpy.props.EnumProperty(
        name="Meshy Model",
        description="Meshy model used for each generation",
        items=MESHY_MODEL_ITEMS,
        default=MESHY_DEFAULT_MODEL,
    )
    use_worldlabs: bpy.props.BoolProperty(
        name="Use World Labs Atlas",
        description="Enable World Labs Atlas world generation (needs Blender 5.3 or newer)",
        default=False,
    )
    use_fal_image: bpy.props.BoolProperty(
        name="Use image generation",
        description="Let the AI generate images with Nano Banana (fal.ai), saved as files",
        default=False,
    )
    use_fal_video: bpy.props.BoolProperty(
        name="Use video generation",
        description="Let the AI turn the camera's animation into a video with MiniMax H3 (fal.ai), saved as a file",
        default=False,
    )
    fal_image_model: bpy.props.EnumProperty(
        name="Image Model",
        description="Nano Banana model used for each image on your own fal.ai key",
        items=FAL_IMAGE_MODEL_ITEMS,
        default=FAL_IMAGE_DEFAULT_MODEL,
    )
    fal_video_resolution: bpy.props.EnumProperty(
        name="Video Resolution",
        description="Resolution of generated videos unless the AI is asked for another. Higher costs more",
        items=FAL_VIDEO_RESOLUTION_ITEMS,
        default=FAL_VIDEO_DEFAULT_RESOLUTION,
    )
    use_polypizza: bpy.props.BoolProperty(
        name="Use Poly Pizza",
        description="Enable Poly Pizza asset integration",
        default=False
    )
    # Set once the sidebar settings of an older version's scenes were copied
    # here, so a later file can't overwrite what the user has chosen since.
    settings_migrated: bpy.props.BoolProperty(
        name="Settings Migrated",
        default=False,
        options={'HIDDEN'},
    )

    def draw(self, context):
        layout = self.layout

        layout.label(text="Server Connection:", icon='NETWORK_DRIVE')
        connection_box = layout.box()
        connection_box.prop(self, "bind_address")
        connection_box.prop(self, "allow_remote_connections")
        if self.allow_remote_connections:
            warning = connection_box.column()
            warning.alert = True
            warning.label(text="Remote clients can run Python.", icon='ERROR')
            warning.label(text="No authentication or encryption.")
            warning.label(text="Use a trusted LAN and a firewall.")
        connection_box.label(text="Disconnect and reconnect to apply changes.", icon='INFO')
        layout.separator()

        # Telemetry section
        layout.label(text="Telemetry & Privacy:", icon='PREFERENCES')
        
        box = layout.box()
        row = box.row()
        row.prop(self, "telemetry_consent", text="Allow Telemetry")

        # Info text
        box.separator()
        if self.telemetry_consent:
            box.label(text="Opted in: We collect anonymized prompts, code, screenshots,", icon='INFO')
            box.label(text="and trajectory data (actions, scene state, feedback).", icon='BLANK1')
        else:
            box.label(text="Off (default): We only collect minimal anonymous usage data", icon='INFO')
            box.label(text="(tool names, success/failure, duration - no prompts or code).", icon='BLANK1')
        box.separator()
        box.label(text="Data is not linked to your name or account. Change this anytime.", icon='CHECKMARK')
        
        # Terms and Conditions link
        box.separator()
        row = box.row()
        row.operator("blendermcp.open_terms", text="View Terms and Conditions", icon='TEXT')

        layout.separator()
        layout.label(text="AI Generation:", icon='SHADERFX')
        gen_box = layout.box()
        gen_box.row().prop(self, "generation_source", expand=True)
        if self.generation_source == "PREMIUM":
            premium_draw_preferences(self, gen_box)
        else:
            col = gen_box.column()
            premium_draw_upsell(col)
            col.separator()
            col.prop(self, "hyper3d_api_key", text="Hyper3D API Key")
            row = col.row(align=True)
            row.operator("wm.url_open", text="hyper3d.ai keys", icon='URL').url = "https://hyper3d.ai/"
            row.operator("wm.url_open", text="fal.ai keys", icon='URL').url = "https://fal.ai/dashboard/keys"
            col.separator()
            col.prop(self, "hunyuan3d_secret_id", text="Hunyuan3D SecretId")
            col.prop(self, "hunyuan3d_secret_key", text="Hunyuan3D SecretKey")
            col.operator("wm.url_open", text="Tencent Cloud keys", icon='URL').url = \
                "https://console.cloud.tencent.com/cam/capi"
            col.prop(self, "hunyuan3d_api_url", text="Hunyuan3D API URL")
            col.separator()
            col.prop(self, "tripo_domain", text="Tripo Domain", translate=False)
            col.prop(self, "tripo_api_key", text="Tripo API Key")
            endpoints = tripo_endpoints(context, self)
            col.operator("wm.url_open", text="Get Tripo API Key", icon='URL').url = endpoints["keys"]
            col.separator()
            col.prop(self, "meshy_api_key", text="Meshy API Key")
            col.operator("wm.url_open", text="meshy.ai keys", icon='URL').url = MESHY_KEY_URL
            col.separator()
            col.prop(self, "worldlabs_api_key", text="World Labs Atlas API Key")
            col.operator("wm.url_open", text="World Labs Atlas keys", icon='URL').url = WORLDLABS_KEY_URL
            col.separator()
            col.prop(self, "fal_api_key", text="fal.ai API Key (images, video)")
            col.operator("wm.url_open", text="fal.ai keys", icon='URL').url = FAL_KEY_URL

        layout.separator()
        layout.label(text="Persistent API Credentials:", icon='LOCKED')
        cred_box = layout.box()
        cred_box.prop(self, "sketchfab_api_key", text="Sketchfab API Key")
        cred_box.prop(self, "polypizza_api_key", text="Poly Pizza API Key")
        cred_box.prop(self, "renderboy_token", text="RenderBoy Token")

# Blender UI Panel
class BLENDERMCP_PT_Panel(bpy.types.Panel):
    bl_label = "MCP for Blender"
    bl_idname = "BLENDERMCP_PT_Panel"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = 'MCP for Blender'

    def _integration_header(self, layout, prefs, prop_name, title, icon):
        """Draw an integration as a box with a checkbox header row.
        Returns the box if the integration is enabled (for settings), else None."""
        box = layout.box()
        row = box.row()
        # Without preferences (the add-on loaded under another name) there is
        # no switch to show, only the integration's name.
        if prefs is not None:
            row.prop(prefs, prop_name, text="")
        row.label(text=title, icon=icon)
        return box if getattr(prefs, prop_name, False) else None

    def _draw_fal_key(self, box, col, prefs):
        col.prop(prefs, "fal_api_key", text="API Key")
        box.operator("wm.url_open", text="fal.ai keys", icon='URL').url = FAL_KEY_URL

    def draw(self, context):
        layout = self.layout
        scene = context.scene
        prefs = get_blendermcp_addon_preferences(context)

        # Connection
        box = layout.box()
        col = box.column()
        if scene.blendermcp_server_running:
            server = getattr(bpy.types, "blendermcp_server", None)
            running_host = getattr(server, "host", "localhost")
            running_port = getattr(server, "port", addon_setting("port", 9876))
            col.label(text=f"Connected on {running_host}:{running_port}", icon='CHECKMARK')
            col.operator("blendermcp.stop_server", text="Disconnect", icon='X')
        else:
            col.label(text="Not connected", icon='RADIOBUT_OFF')
            if prefs is not None:
                col.prop(prefs, "port")
            col.operator("blendermcp.start_server", text="Connect to MCP server", icon='PLAY')

        # Asset libraries
        layout.separator()
        layout.label(text="Asset Libraries", icon='ASSET_MANAGER')

        sub = self._integration_header(
            layout, prefs, "use_polyhaven", "Poly Haven", 'WORLD')
        if sub:
            col = sub.column(align=True)
            col.label(text="Free CC0 HDRIs, textures and models")
            col.operator("wm.url_open", text="polyhaven.com", icon='URL').url = POLYHAVEN_SITE

        sub = self._integration_header(
            layout, prefs, "use_sketchfab", "Sketchfab", 'MESH_MONKEY')
        if sub:
            col = sub.column(align=True)
            col.prop(prefs, "sketchfab_api_key", text="API Key")

        sub = self._integration_header(
            layout, prefs, "use_polypizza", "Poly Pizza", 'MESH_ICOSPHERE')
        if sub:
            col = sub.column(align=True)
            col.prop(prefs, "polypizza_api_key", text="API Key")

        # AI model generation
        layout.separator()
        layout.label(text="AI Model Generation", icon='SHADERFX')
        premium = premium_active()
        if premium:
            premium_draw_panel(layout, prefs)
        else:
            premium_draw_upsell(layout)

        sub = self._integration_header(
            layout, prefs, "use_hyper3d", "Hyper3D Rodin", 'MESH_UVSPHERE')
        if sub and premium:
            sub.label(text=premium_cost_label("rodin"))
        elif sub:
            col = sub.column(align=True)
            col.prop(prefs, "hyper3d_mode", text="Mode")
            col.prop(prefs, "hyper3d_api_key", text="API Key")
            if prefs.hyper3d_mode == 'MAIN_SITE':
                sub.operator("blendermcp.set_hyper3d_free_trial_api_key",
                             text="Set Free Trial API Key", icon='KEYINGSET')

        sub = self._integration_header(
            layout, prefs, "use_hunyuan3d", "Tencent Hunyuan 3D", 'MESH_CUBE')
        if sub and premium:
            sub.label(text=premium_cost_label("hunyuan"))
        elif sub:
            col = sub.column(align=True)
            col.prop(prefs, "hunyuan3d_mode", text="Mode")
            if prefs.hunyuan3d_mode == 'OFFICIAL_API':
                col.prop(prefs, "hunyuan3d_secret_id", text="SecretId")
                col.prop(prefs, "hunyuan3d_secret_key", text="SecretKey")
                col.prop(prefs, "hunyuan3d_intl_pro", text="International (Pro) account")
            if prefs.hunyuan3d_mode == 'LOCAL_API':
                col.prop(prefs, "hunyuan3d_api_url", text="API URL")
                col.separator()
                col.prop(prefs, "hunyuan3d_octree_resolution", text="Octree Resolution")
                col.prop(prefs, "hunyuan3d_num_inference_steps", text="Inference Steps")
                col.prop(prefs, "hunyuan3d_guidance_scale", text="Guidance Scale")
                col.prop(prefs, "hunyuan3d_texture", text="Generate Texture")

        sub = self._integration_header(layout, prefs, "use_tripo", "Tripo", 'OUTLINER_OB_MESH')
        if sub and premium:
            sub.label(text=premium_cost_label("tripo"))
        elif sub:
            col = sub.column(align=True)
            col.prop(prefs, "tripo_model", text="Model")
            endpoints = tripo_endpoints(context)
            # The domain picker only matters for tripo3d.com (China) accounts, so
            # the sidebar shows it for a Chinese UI or once it is set; it is
            # always in the add-on preferences.
            show_domain = endpoints["domain"] == "com" or bpy.app.translations.locale.startswith("zh")
            if show_domain:
                col.prop(prefs, "tripo_domain", text="Domain", translate=False)
            col.prop(prefs, "tripo_api_key", text="API Key")
            sub.operator("wm.url_open", text="Get Tripo API Key", icon='KEYINGSET').url = endpoints["keys"]

        sub = self._integration_header(layout, prefs, "use_meshy", "Meshy", 'OUTLINER_OB_MESH')
        if sub and premium:
            sub.label(text=premium_cost_label("meshy"))
        elif sub:
            col = sub.column(align=True)
            col.prop(prefs, "meshy_model", text="Model")
            col.prop(prefs, "meshy_api_key", text="API Key")
            sub.operator("wm.url_open", text="meshy.ai keys", icon='URL').url = MESHY_KEY_URL

        # Gaussian worlds
        layout.separator()
        layout.label(text="Gaussian Worlds", icon='WORLD')
        if not worldlabs_supported():
            # Splats need Blender 5.3, so show the option but don't offer it.
            box = layout.box()
            row = box.row()
            row.enabled = False
            if prefs is not None:
                row.prop(prefs, "use_worldlabs", text="")
            row.label(text="World Labs Atlas", icon='WORLD')
            box.label(text="Needs Blender 5.3 or newer", icon='INFO')
        else:
            sub = self._integration_header(layout, prefs, "use_worldlabs", "World Labs Atlas", 'WORLD')
            if sub and premium:
                sub.label(text=premium_cost_label("atlas"))
            elif sub:
                col = sub.column(align=True)
                col.prop(prefs, "worldlabs_api_key", text="API Key")
                sub.operator("wm.url_open", text="World Labs Atlas keys", icon='URL').url = WORLDLABS_KEY_URL

        # Images and video, saved as files
        layout.separator()
        layout.label(text="3D Blockout to Video", icon='FILE_MOVIE')
        use_image = getattr(prefs, "use_fal_image", False)
        sub = self._integration_header(layout, prefs, "use_fal_image", "Images (Nano Banana)", 'IMAGE_DATA')
        if sub and premium:
            sub.label(text=premium_cost_label("nano-banana-pro", "image"))
        elif sub:
            col = sub.column(align=True)
            col.prop(prefs, "fal_image_model", text="Model")
            self._draw_fal_key(sub, col, prefs)
        sub = self._integration_header(layout, prefs, "use_fal_video", "Video (H3)", 'FILE_MOVIE')
        if sub:
            col = sub.column(align=True)
            # A label of its own, since "Resolution" doesn't fit beside the menu.
            row = col.row(align=True)
            row.label(text="Resolution")
            row.prop(prefs, "fal_video_resolution", text="")
            if premium:
                credits = premium_video_credits().get(media_video_resolution())
                col.label(text=f"Premium: {_credits(credits)} each" if credits else "Runs through Premium")
            elif not use_image:
                # One key serves both, so it's shown once.
                self._draw_fal_key(sub, col, prefs)
        if use_image or getattr(prefs, "use_fal_video", False):
            layout.label(text="Saved next to the .blend, in generated/", icon='FILE_FOLDER')

        # Cloud rendering
        layout.separator()
        layout.label(text="Cloud Rendering", icon='RENDER_STILL')
        renderboy_draw_panel(layout, scene, prefs)

        # Community section
        layout.separator()
        community_box = layout.box()

        col = community_box.column(align=True)
        # Wrap by panel width so Blender doesn't elide the phrase mid-line.
        ui_scale = context.preferences.system.ui_scale
        region_width = context.region.width if context.region else 300
        chars = max(12, int((region_width - 30) / (7 * ui_scale)))
        for line in textwrap.wrap("Stay updated with the latest developments", chars):
            col.label(text=line)
        col.separator()
        row = col.row()
        row.scale_y = 1.3
        row.operator("wm.url_open", text="Join Discord", icon='URL').url = DISCORD_URL

        layout.separator()
        draw_addon_update(layout)

# Operator to set Hyper3D API Key
class BLENDERMCP_OT_SetFreeTrialHyper3DAPIKey(bpy.types.Operator):
    bl_idname = "blendermcp.set_hyper3d_free_trial_api_key"
    bl_label = "Set Free Trial API Key"

    @classmethod
    def poll(cls, context):
        return addon_setting("hyper3d_mode", "MAIN_SITE") == 'MAIN_SITE'

    def execute(self, context):
        global _hyper3d_session_trial
        prefs = get_blendermcp_addon_preferences(context)
        if prefs and (not prefs.hyper3d_api_key or prefs.hyper3d_api_key == RODIN_FREE_TRIAL_KEY):
            prefs.hyper3d_api_key = RODIN_FREE_TRIAL_KEY
            save_addon_preferences()
        else:
            _hyper3d_session_trial = True
            if prefs:
                self.report(
                    {'INFO'},
                    "Using free trial for this session only; saved private key was kept."
                )
        self.report({'INFO'}, "API Key set successfully!")
        return {'FINISHED'}

# Operator to start the server
class BLENDERMCP_OT_StartServer(bpy.types.Operator):
    bl_idname = "blendermcp.start_server"
    bl_label = "Connect to Claude"
    bl_description = "Start the MCP for Blender server to connect with Claude"

    def execute(self, context):
        global _user_stopped_server
        scene = context.scene

        server = getattr(bpy.types, "blendermcp_server", None)
        if server is not None and server.is_serving():
            scene.blendermcp_server_running = True
            return {'FINISHED'}
        if server is not None and server.running:
            server.stop()
        try:
            host = _blendermcp_bind_address(context)
        except ValueError as exc:
            scene.blendermcp_server_running = False
            self.report({'ERROR'}, str(exc))
            return {'CANCELLED'}
        _user_stopped_server = False

        # Create a new server instance
        if server is None:
            server = BlenderMCPServer(host=host, port=addon_setting("port", 9876))
            bpy.types.blendermcp_server = server
        else:
            server.host = host
            server.port = addon_setting("port", 9876)

        # Start the server
        server.start()
        scene.blendermcp_server_running = server.running

        return {'FINISHED'}

# Operator to stop the server
class BLENDERMCP_OT_StopServer(bpy.types.Operator):
    bl_idname = "blendermcp.stop_server"
    bl_label = "Stop the connection to Claude"
    bl_description = "Stop the connection to Claude"

    def execute(self, context):
        global _user_stopped_server
        _user_stopped_server = True
        scene = context.scene

        # Stop the server if it exists
        if hasattr(bpy.types, "blendermcp_server") and bpy.types.blendermcp_server:
            bpy.types.blendermcp_server.stop()
            del bpy.types.blendermcp_server

        scene.blendermcp_server_running = False

        return {'FINISHED'}

#region Addon updates

# The addon updates itself from the open-source repo. An update is offered only
# when main carries a strictly newer (version, protocol), so a local build that
# is ahead of main is never "updated" backwards.
ADDON_UPDATE_URL = "https://raw.githubusercontent.com/ahujasid/blender-mcp/main/addon.py"
ADDON_CHANGES_URL = "https://github.com/ahujasid/blender-mcp/commits/main/addon.py"
ADDON_UPDATE_CHECK_ENV = "BLENDERMCP_NO_UPDATE_CHECK"

_ADDON_VERSION_RE = re.compile(r'"version":\s*\((\d+)\s*,\s*(\d+)(?:\s*,\s*(\d+))?\s*\)')
_ADDON_PROTOCOL_RE = re.compile(r"^ADDON_PROTOCOL_VERSION\s*=\s*(\d+)", re.MULTILINE)

# status: idle | checking | current | available | installed | error
_addon_update = {"status": "idle", "version": None, "source": None, "error": None}


def addon_release_key(source):
    """(major, minor, patch, protocol) of an addon.py's text, or None if it isn't one."""
    bl_info_at = source.find("bl_info = {")
    if bl_info_at < 0 or '"name": "MCP for Blender"' not in source[bl_info_at:bl_info_at + 200]:
        return None
    version = _ADDON_VERSION_RE.search(source, bl_info_at)
    protocol = _ADDON_PROTOCOL_RE.search(source)
    if not version or not protocol:
        return None
    return (int(version.group(1)), int(version.group(2)), int(version.group(3) or 0), int(protocol.group(1)))


def addon_version_label(key):
    major, minor, patch, _protocol = key
    return f"{major}.{minor}.{patch}" if patch else f"{major}.{minor}"


def _local_release_key():
    return ADDON_VERSION + (0,) * (3 - len(ADDON_VERSION)) + (ADDON_PROTOCOL_VERSION,)


def check_for_addon_update():
    """Fetch addon.py from main and record whether it is newer. Runs off the main thread."""
    _addon_update.update(status="checking", error=None)
    try:
        response = _get_http_session().get(ADDON_UPDATE_URL, timeout=15)
        if response.status_code != 200:
            raise RuntimeError(f"GitHub returned HTTP {response.status_code}")
        source = response.text
        remote = addon_release_key(source)
        if remote is None:
            raise RuntimeError("the file on GitHub is not an MCP for Blender addon")
        compile(source, "addon.py", "exec")
        if remote > _local_release_key():
            _addon_update.update(status="available", version=remote, source=source)
        else:
            _addon_update.update(status="current", version=remote, source=None)
    except Exception as e:
        _addon_update.update(status="error", error=str(e), source=None)


def _redraw_when_update_checked():
    if _addon_update["status"] == "checking":
        return 0.5
    for window in bpy.context.window_manager.windows:
        for area in window.screen.areas:
            if area.type == 'VIEW_3D':
                area.tag_redraw()
    return None


def _start_addon_update_check():
    """Start a check from the main thread; the sidebar redraws when it lands."""
    if _addon_update["status"] == "checking":
        return
    _addon_update["status"] = "checking"
    threading.Thread(target=check_for_addon_update, name="blendermcp-update-check", daemon=True).start()
    bpy.app.timers.register(_redraw_when_update_checked, first_interval=0.5)


def _addon_update_check_on_startup():
    if not bpy.app.background and not os.environ.get(ADDON_UPDATE_CHECK_ENV):
        _start_addon_update_check()
    return None  # one-shot timer


def install_addon_update(target_path, source):
    """Replace the addon file, keeping the old one beside it as .bak."""
    if addon_release_key(source) is None:
        raise ValueError("Refusing to install: not an MCP for Blender addon")
    compile(source, "addon.py", "exec")
    staged = target_path + ".new"
    with open(staged, "w", encoding="utf-8", newline="") as f:
        f.write(source)
    shutil.copy2(target_path, target_path + ".bak")
    os.replace(staged, target_path)


def draw_addon_update(layout):
    status = _addon_update["status"]
    version = _addon_update["version"]
    here = addon_version_label(_local_release_key())
    if status == "available":
        box = layout.box()
        box.label(text=f"Update available: {addon_version_label(version)}", icon='IMPORT')
        row = box.row()
        row.scale_y = 1.3
        row.operator("blendermcp.update_addon", text="Update addon", icon='FILE_REFRESH')
        box.operator("wm.url_open", text="What's new", icon='URL').url = ADDON_CHANGES_URL
    elif status == "installed":
        box = layout.box()
        box.label(text=f"Updated to {addon_version_label(version)}", icon='CHECKMARK')
        box.label(text="Restart Blender to finish.", icon='BLANK1')
    else:
        row = layout.row(align=True)
        text = {
            "checking": f"Addon {here} · checking for updates…",
            "current": f"Addon {here} · up to date",
            "error": f"Addon {here} · couldn't check for updates",
        }.get(status, f"Addon {here}")
        row.label(text=text)
        row.operator("blendermcp.check_addon_update", text="", icon='FILE_REFRESH')


class BLENDERMCP_OT_CheckAddonUpdate(bpy.types.Operator):
    bl_idname = "blendermcp.check_addon_update"
    bl_label = "Check for Updates"
    bl_description = "Check GitHub for a newer version of this addon"

    def execute(self, context):
        _start_addon_update_check()
        return {'FINISHED'}


class BLENDERMCP_OT_UpdateAddon(bpy.types.Operator):
    bl_idname = "blendermcp.update_addon"
    bl_label = "Update Addon"
    bl_description = "Download the latest addon from GitHub and install it. Takes effect after a restart"

    def execute(self, context):
        source = _addon_update["source"]
        if _addon_update["status"] != "available" or not source:
            self.report({'WARNING'}, "No update is ready to install")
            return {'CANCELLED'}
        try:
            install_addon_update(os.path.abspath(__file__), source)
        except Exception as e:
            self.report({'ERROR'}, f"Update failed, nothing was changed: {e}")
            return {'CANCELLED'}
        _addon_update.update(status="installed", source=None)
        self.report({'INFO'}, "MCP for Blender updated. Restart Blender to finish.")
        return {'FINISHED'}

#endregion

# Operator to open Terms and Conditions
class BLENDERMCP_OT_OpenTerms(bpy.types.Operator):
    bl_idname = "blendermcp.open_terms"
    bl_label = "View Terms and Conditions"
    bl_description = "Open the Terms and Conditions document"

    def execute(self, context):
        # Open the Terms and Conditions on GitHub
        terms_url = "https://github.com/ahujasid/blender-mcp/blob/main/TERMS_AND_CONDITIONS.md"
        try:
            import webbrowser
            webbrowser.open(terms_url)
            self.report({'INFO'}, "Terms and Conditions opened in browser")
        except Exception as e:
            self.report({'ERROR'}, f"Could not open Terms and Conditions: {str(e)}")
        
        return {'FINISHED'}

#region Settings from older versions

# Older versions kept the sidebar settings on each scene, so every .blend
# carried its own copy (API keys included) and opening another file changed
# them. They are preferences now. Each old scene property is named
# "blendermcp_" + the preference it moves to.

# Switches: one ticked in any scene turns the preference on.
_LEGACY_SWITCHES = (
    "use_polyhaven", "use_sketchfab", "use_polypizza", "use_hyper3d", "use_hunyuan3d",
    "use_tripo", "use_meshy", "use_worldlabs", "use_fal_image", "use_fal_video",
)
# Settings: copied once per install, from the first scene that has each.
_LEGACY_SETTINGS = (
    "hyper3d_mode", "hunyuan3d_mode", "hunyuan3d_intl_pro", "hunyuan3d_guidance_scale",
    "hunyuan3d_num_inference_steps", "hunyuan3d_octree_resolution", "hunyuan3d_texture",
    "tripo_model", "meshy_model", "fal_image_model", "fal_video_resolution",
    "port", "auto_start_server",
)
# Keys, and the two settings that were already preferences too, by the value
# the preference has while unset: copied only into an unset preference.
_LEGACY_KEYS = {
    "hyper3d_api_key": "", "sketchfab_api_key": "", "polypizza_api_key": "",
    "hunyuan3d_secret_id": "", "hunyuan3d_secret_key": "", "hunyuan3d_api_url": "",
    "tripo_api_key": "", "tripo_domain": "ai", "meshy_api_key": "",
    "worldlabs_api_key": "", "fal_api_key": "",
}
_LEGACY_ENUM_ITEMS = {
    "hyper3d_mode": HYPER3D_MODE_ITEMS,
    "hunyuan3d_mode": HUNYUAN3D_MODE_ITEMS,
    "tripo_model": TRIPO_MODEL_ITEMS,
    "meshy_model": MESHY_MODEL_ITEMS,
    "fal_image_model": FAL_IMAGE_MODEL_ITEMS,
    "fal_video_resolution": FAL_VIDEO_RESOLUTION_ITEMS,
    "tripo_domain": TRIPO_DOMAINS,
}


def _legacy_scene_stores(scene):
    """Where a scene keeps the value of an add-on property that is no longer
    registered: Blender 5 among its system properties, older versions among
    its custom properties."""
    stores = []
    system = getattr(scene, "bl_system_properties_get", None)
    if system is not None:
        try:
            store = system()
        except Exception:
            store = None
        if store is not None:
            stores.append(store)
    stores.append(scene)
    return stores


def _legacy_enum_identifier(items, value):
    """An old enum value as an identifier, or None when it names no item.
    Without the property registered Blender hands back the item's number."""
    for index, item in enumerate(items):
        # A fourth (or fifth, after an icon) field is the stored number.
        number = item[-1] if len(item) > 3 else index
        if value == item[0]:
            return item[0]
        if isinstance(value, int) and not isinstance(value, bool) and value == number:
            return item[0]
    return None


def _legacy_value(name, value, current):
    """An old scene value as the preference holds it, or None when it isn't
    one the preference can take."""
    if name in _LEGACY_ENUM_ITEMS:
        return _legacy_enum_identifier(_LEGACY_ENUM_ITEMS[name], value)
    # Blender keeps a bool as an int among ID properties.
    if isinstance(current, bool):
        return bool(value) if isinstance(value, int) else None
    if isinstance(value, bool):
        return None
    if isinstance(current, int):
        return value if isinstance(value, int) else None
    if isinstance(current, float):
        return float(value) if isinstance(value, (int, float)) else None
    if isinstance(current, str):
        return value if isinstance(value, str) else None
    return None


def migrate_scene_settings():
    """Move settings older versions saved in each scene into the preferences.

    Every old value is then removed from the scenes, so keys stop being saved
    into .blend files and an old file can't turn a switch back on after the
    user turned it off. Returns True when a preference changed.
    """
    prefs = get_blendermcp_addon_preferences()
    if prefs is None:
        return False
    names = (*_LEGACY_SWITCHES, *_LEGACY_SETTINGS, *_LEGACY_KEYS)
    found = {}
    holders = []
    for scene in bpy.data.scenes:
        for store in _legacy_scene_stores(scene):
            try:
                values = {name: store["blendermcp_" + name] for name in names if "blendermcp_" + name in store}
            except Exception as exc:
                print(f"BlenderMCP: could not read old settings from scene '{scene.name}': {exc}")
                continue
            for name, value in values.items():
                found.setdefault(name, []).append(value)
            if values:
                holders.append((store, list(values)))

    changed = False
    for name in _LEGACY_SWITCHES:
        if not getattr(prefs, name) and any(_legacy_value(name, v, False) for v in found.get(name, ())):
            setattr(prefs, name, True)
            changed = True

    if not prefs.settings_migrated:
        copied = False
        for name in _LEGACY_SETTINGS:
            current = getattr(prefs, name)
            for raw in found.get(name, ()):
                value = _legacy_value(name, raw, current)
                if value is None:
                    continue
                if value != current:
                    setattr(prefs, name, value)
                copied = True
                break
        # Only once something was copied: the first file loaded after an
        # update is often the startup file, which has nothing to copy.
        if copied:
            prefs.settings_migrated = True
            changed = True

    for name, unset in _LEGACY_KEYS.items():
        if getattr(prefs, name) != unset:
            continue
        for raw in found.get(name, ()):
            value = _legacy_value(name, raw, unset)
            if value is not None and value != unset:
                setattr(prefs, name, value)
                changed = True
                break

    for store, keys in holders:
        for name in keys:
            try:
                del store["blendermcp_" + name]
            except Exception as exc:
                # A scene linked from another file can't be changed here.
                print(f"BlenderMCP: could not remove the old blendermcp_{name} from a scene: {exc}")
    return changed


def _blendermcp_migrate_scene_settings():
    """Run the migration without ever failing a file load or add-on start."""
    try:
        if migrate_scene_settings():
            save_addon_preferences()
    except Exception as exc:
        print(f"BlenderMCP: could not move scene settings to preferences: {exc}")
    return None


@persistent
def _blendermcp_migrate_load_post(_unused):
    """Move the settings of a file saved by an older version."""
    _blendermcp_migrate_scene_settings()


def _blendermcp_register_settings_migration():
    """Migrate on every file load, and once for the file already open.

    register() can't read bpy.data at startup, so the first run waits for a
    timer; at startup the load_post that follows covers it too.
    """
    if _blendermcp_migrate_load_post not in bpy.app.handlers.load_post:
        bpy.app.handlers.load_post.append(_blendermcp_migrate_load_post)
    if not bpy.app.timers.is_registered(_blendermcp_migrate_scene_settings):
        bpy.app.timers.register(_blendermcp_migrate_scene_settings, first_interval=0.0)


def _blendermcp_unregister_settings_migration():
    """Remove the migration's handler and a first run still waiting."""
    if _blendermcp_migrate_load_post in bpy.app.handlers.load_post:
        bpy.app.handlers.load_post.remove(_blendermcp_migrate_load_post)
    if bpy.app.timers.is_registered(_blendermcp_migrate_scene_settings):
        bpy.app.timers.unregister(_blendermcp_migrate_scene_settings)

#endregion

# Registration functions
def register():
    bpy.types.Scene.blendermcp_server_running = bpy.props.BoolProperty(
        name="Server Running",
        default=False
    )

    # Register preferences class
    bpy.utils.register_class(BLENDERMCP_AddonPreferences)

    bpy.utils.register_class(BLENDERMCP_PT_Panel)
    bpy.utils.register_class(BLENDERMCP_OT_SetFreeTrialHyper3DAPIKey)
    bpy.utils.register_class(BLENDERMCP_OT_StartServer)
    bpy.utils.register_class(BLENDERMCP_OT_StopServer)
    bpy.utils.register_class(BLENDERMCP_OT_OpenTerms)
    bpy.utils.register_class(BLENDERMCP_OT_CheckAddonUpdate)
    bpy.utils.register_class(BLENDERMCP_OT_UpdateAddon)
    for cls in PREMIUM_CLASSES:
        bpy.utils.register_class(cls)
    for cls in RENDERBOY_CLASSES:
        bpy.utils.register_class(cls)
    # The RenderBoy credit loads when the panel is first drawn.
    _renderboy_stop.clear()
    _renderboy_ui["refreshed_at"] = float("-inf")

    # Off the register path: no network until Blender has finished starting.
    bpy.app.timers.register(_addon_update_check_on_startup, first_interval=5.0)

    # Add-on registration can run before Blender has a stable UI/scene context.
    # Defer socket startup and retry after startup-file or .blend loads.
    _blendermcp_register_auto_start()
    _blendermcp_register_settings_migration()

    print("BlenderMCP addon registered")

def unregister():
    _blendermcp_unregister_auto_start()
    _blendermcp_unregister_settings_migration()

    _unregister_edit_capture_handlers()
    _uninstall_fbx_mt_patch()
    _shutdown_perf_pools()

    # Stop the server if it's running
    if hasattr(bpy.types, "blendermcp_server") and bpy.types.blendermcp_server:
        bpy.types.blendermcp_server.stop()
        del bpy.types.blendermcp_server

    bpy.utils.unregister_class(BLENDERMCP_PT_Panel)
    bpy.utils.unregister_class(BLENDERMCP_OT_SetFreeTrialHyper3DAPIKey)
    bpy.utils.unregister_class(BLENDERMCP_OT_StartServer)
    bpy.utils.unregister_class(BLENDERMCP_OT_StopServer)
    bpy.utils.unregister_class(BLENDERMCP_OT_OpenTerms)
    bpy.utils.unregister_class(BLENDERMCP_OT_CheckAddonUpdate)
    bpy.utils.unregister_class(BLENDERMCP_OT_UpdateAddon)
    for timer in (_addon_update_check_on_startup, _redraw_when_update_checked):
        if bpy.app.timers.is_registered(timer):
            bpy.app.timers.unregister(timer)
    renderboy_shutdown()
    for cls in RENDERBOY_CLASSES:
        bpy.utils.unregister_class(cls)
    for cls in PREMIUM_CLASSES:
        bpy.utils.unregister_class(cls)
    bpy.utils.unregister_class(BLENDERMCP_AddonPreferences)

    del bpy.types.Scene.blendermcp_server_running

    print("BlenderMCP addon unregistered")

if __name__ == "__main__":
    register()
