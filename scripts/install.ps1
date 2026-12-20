<#
.SYNOPSIS
    Installs the optimized mcp-for-blender addon (+ optional Rust SIMD DLL) and
    Blender 5.2 io_scene_gltf2 override into user-level AppData folders.
    Never modifies Program Files.
#>
param(
    [string]$BlenderVersion = "5.2",
    [switch]$SkipRustBuild,
    [switch]$SkipGltf2
)

$ErrorActionPreference = "Stop"
$RepoRoot = Split-Path -Parent $PSScriptRoot
$AddonDir = Join-Path $env:APPDATA "Blender Foundation\Blender\$BlenderVersion\scripts\addons"
$OptServerDir = Join-Path $env:APPDATA "BlenderMCP\opt_server"

New-Item -ItemType Directory -Force -Path $AddonDir | Out-Null
New-Item -ItemType Directory -Force -Path $OptServerDir | Out-Null

# 1. Back up existing addon once
$LiveAddon = Join-Path $AddonDir "blender_mcp_addon.py"
$OrigBak = Join-Path $AddonDir "blender_mcp_addon.py.orig.bak"
if ((Test-Path $LiveAddon) -and -not (Test-Path $OrigBak)) {
    Copy-Item -LiteralPath $LiveAddon -Destination $OrigBak
    Write-Host "Saved original addon backup to $OrigBak"
}

# 2. Install optimized addon and server package
Copy-Item -LiteralPath (Join-Path $RepoRoot "mcp-for-blender\blender_mcp\bundled\addon.py") -Destination $LiveAddon -Force
$DestPkg = Join-Path $OptServerDir "blender_mcp"
if (Test-Path $DestPkg) { Remove-Item -LiteralPath $DestPkg -Recurse -Force }
Copy-Item -LiteralPath (Join-Path $RepoRoot "mcp-for-blender\blender_mcp") -Destination $DestPkg -Recurse -Force
Write-Host "Installed optimized blender_mcp_addon.py and blender_mcp server package."

# 3. Optional: compile native Rust SIMD PNG/zlib accelerator (bmcp_native.dll)
if (-not $SkipRustBuild) {
    $Cargo = Get-Command cargo -ErrorAction SilentlyContinue
    if ($Cargo) {
        $CrateDir = Join-Path $RepoRoot "mcp-for-blender\bmcp_native_rs"
        Write-Host "Building bmcp_native.dll with cargo --release..."
        Push-Location $CrateDir
        try {
            & cargo build --release
            if ($LASTEXITCODE -eq 0) {
                $Dll = Join-Path $CrateDir "target\release\bmcp_native.dll"
                Copy-Item -LiteralPath $Dll -Destination (Join-Path $AddonDir "bmcp_native.dll") -Force
                Copy-Item -LiteralPath $Dll -Destination (Join-Path $DestPkg "bundled\bmcp_native.dll") -Force
                Write-Host "Installed bmcp_native.dll."
            }
        } finally {
            Pop-Location
        }
    } else {
        Write-Warning "cargo not found; skipping bmcp_native.dll (pure-Python fallback will be used automatically)."
    }
}

# 4. Install user-level io_scene_gltf2 override for Blender 5.2
if (-not $SkipGltf2) {
    $GltfDest = Join-Path $AddonDir "modules\io_scene_gltf2"
    New-Item -ItemType Directory -Force -Path (Split-Path -Parent $GltfDest) | Out-Null
    if (Test-Path $GltfDest) { Remove-Item -LiteralPath $GltfDest -Recurse -Force }
    Copy-Item -LiteralPath (Join-Path $RepoRoot "io_scene_gltf2\io_scene_gltf2") -Destination $GltfDest -Recurse -Force
    Write-Host "Installed user-level io_scene_gltf2 override to $GltfDest."
}

Write-Host "`nDone! Restart Blender $BlenderVersion (or disable/re-enable the MCP for Blender addon)."
