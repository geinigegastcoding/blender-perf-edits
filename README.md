# Blender 5.2 Performance Edits (`mcp-for-blender` + `io_scene_gltf2`)

General-purpose, parity-verified performance optimizations for two open-source Blender 5.2 components—without modifying Blender's `Program Files` installation:

1. **[`mcp-for-blender`](mcp-for-blender/)** (upstream [`ahujasid/blender-mcp`](https://github.com/ahujasid/blender-mcp) v2.6.7) — Rounds 1–5 optimization stack + optional Rust SIMD accelerator crate ([`bmcp_native_rs`](mcp-for-blender/bmcp_native_rs/)).
2. **[`io_scene_gltf2`](io_scene_gltf2/)** (upstream Blender 5.2 built-in glTF 2.0 importer/exporter) — user-level addon module override accelerating mesh/attribute extraction, animation sampling, and binary buffer export.

---

## 1. `mcp-for-blender` Optimizations (Rounds 1–5)

### Highlights
- **Native Rust SIMD DLL (`bmcp_native_rs` → `bmcp_native.dll`, with pure-Python fallback):**
  - Parallel-strip lossless PNG encoder (`zlib-rs` + PNG Sub filter + `crc32fast` + `simd-adler32` + `rayon`) reading OpenGL bottom-up buffers directly without NumPy flip copies (`~0.47 ms` for 360×360 RGB, `~2.83 ms` for 1500×1000 RGB).
  - SIMD `zlib-rs` array compression for `io_scene_fbx` plus pre-packed `fbx_utils` property emission (cleanly restored on addon unregister).
- **Win32 `WndProc` instant main-thread dispatch + adaptive burst coalescing:**
  - Subclasses Blender's `GHOST_WindowClass` HWND on `WM_APP + 0x42` and avoids Blender's polling `bpy.app.timers` 5 ms sleep + VSync `SwapBuffers` stall between back-to-back tool calls (`5.56 ms` → `0.26 ms` median burst RTT), yielding cleanly after bursts and file reloads, and unhooking cleanly on `stop()` / `WM_NCDESTROY`.
- **Native `look` handler + single grow-only `GPUOffScreen` + NDC sub-rect + `glReadPixels`:**
  - Replaces per-call script compilation with a native `"look"` command (with automatic fallback for older addons).
  - Uses EEVEE `GPUOffScreen.draw_view3d` with `hide_render` visibility sync (preserving selection/active state) and `film_transparent` alpha support, falling back automatically for Cycles, Workbench, or active compositors.
  - Keeps one persistent grow-only `GPUOffScreen` (`1536×1536` bucket, capped at `2048`) to prevent `~105 ms` EEVEE `GPUViewport` destroy/re-init stalls and VRAM spill across varying resolutions, reading only the `(0, 0, w, h)` sub-rect via `glReadPixels(GL_RGB / GL_RGBA)` with `GL_PACK_ALIGNMENT=1`.
  - Lazy `gpu.init()` + `atexit` cleanup enables `--background` headless GPU offscreen rendering cleanly.
- **Guarded `_fast_ops_context` inside `execute_code`:**
  - Accelerates `mesh.primitive_{cube,cylinder,cone,ico_sphere,uv_sphere,plane}_add`, `object.transform_apply` (with shear/parent/modifier/negative-scale guards), `object.modifier_apply` (`BEVEL`), zero-flush BMesh `object.join` (exact material-slot `None` parity + strict guards), `shade_flat`/`shade_smooth`, `origin_set(ORIGIN_CURSOR)`, `select_all(DESELECT)`, no-op `mode_set`, and EEVEE `render.render(write_still=True)`.
  - Pauses cyclic GC during `execute_code` (always restored in `finally:`).
- **Wire & protocol speedups (Rounds 1–3 + Round 5):**
  - Incremental scene dirty tracker + wire deltas for `get_world_state_snapshot` / `get_scene_summary` / `list_scene_items`.
  - Compact NDJSON framing, `TCP_NODELAY`, and TCP error keepalive (`_BlenderCommandError`) so Blender-reported errors do not tear down the persistent socket and preserve clean formatted tracebacks.

### Benchmark Summary (Live GUI Blender 5.2, 3×3 Rotated Interleaved Medians, 77-Call Real Session)

| Workload / Category | Stock (`orig`) | Round 4 | Round 5 | Speedup vs Stock |
|---|---:|---:|---:|---:|
| **All 77 calls (sum)** | 18.27 s | 8.31 s | **7.09 s** | **2.58×** |
| **76 warm calls (excl. cold shader compile)** | 17.49 s | 7.91 s | **6.64 s** | **2.64×** |
| `get_addon_status` + `get_scene_info` (7) | 2.56 s | 0.08 s | **0.03 s** | **88.4×** |
| `look` rendered (7) | 3.15 s | 1.11 s | **0.73 s** | **4.33×** |
| `look` material warm (7) | 0.91 s | 0.45 s | **0.26 s** | **3.53×** |
| Small / remaining calls (41) | 1.72 s | 0.63 s | **0.47 s** | **3.64×** |
| `bpy.ops` modeling scripts (10) | 3.15 s | 1.19 s | **1.05 s** | **2.99×** |
| `io_scene_fbx` batch exports (3) | 0.86 s | 0.65 s | **0.55 s** | **1.56×** |

Verified on Blender 5.2.1 LTS (Windows 11, RTX 5060) with `73/73` text/error parity, `12/12` PNG pixel parity (worst mean absolute diff `0.00053`), `20/20` incremental cache mutation-parity tests, and cross-version server/addon fallback compatibility.

---

## 2. `io_scene_gltf2` Optimizations (Blender 5.2)

User-level override in `%APPDATA%\Blender Foundation\Blender\5.2\scripts\addons\modules\io_scene_gltf2` (20 modified modules; full diff in [`io_scene_gltf2/patches/io_scene_gltf2_blender52_perf.patch`](io_scene_gltf2/patches/io_scene_gltf2_blender52_perf.patch)):
- Vectorized mesh primitive/attribute extraction and buffer serialization.
- Faster animation keyframe sampling & caching across armature, object, data, and shapekey channels.
- Optimized glTF math utilities and importer mesh/animation paths.

---

## Installation & Revert (Windows)

```powershell
# Install optimized addon, build bmcp_native.dll (if Rust/cargo is installed), and install io_scene_gltf2 override
.\scripts\install.ps1

# Revert everything back to stock
.\scripts\revert.ps1
```

To build `bmcp_native.dll` manually:
```powershell
cd mcp-for-blender\bmcp_native_rs
cargo build --release
```
Copy `target\release\bmcp_native.dll` next to `blender_mcp_addon.py` (and `blender_mcp\bundled\`). If omitted or on macOS/Linux, the addon falls back automatically to pure Python.

---

## Licenses & Upstream Attribution
- **`mcp-for-blender/`**: Based on [`ahujasid/blender-mcp`](https://github.com/ahujasid/blender-mcp) (`mcp-for-blender` v2.6.7) by Siddharth Ahuja, licensed under **GPL-3.0-or-later** ([`LICENSE`](mcp-for-blender/LICENSE)) and **MIT** ([`LICENSE-MIT`](mcp-for-blender/LICENSE-MIT)).
- **`io_scene_gltf2/`**: Based on Blender 5.2's `io_scene_gltf2` (Khronos Group / Blender Authors), licensed under **Apache-2.0**.
