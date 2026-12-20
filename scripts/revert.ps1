<#
.SYNOPSIS
    Reverts user-level Blender MCP and io_scene_gltf2 performance overrides back to stock.
#>
param(
    [string]$BlenderVersion = "5.2"
)

$ErrorActionPreference = "Stop"
$AddonDir = Join-Path $env:APPDATA "Blender Foundation\Blender\$BlenderVersion\scripts\addons"
$LiveAddon = Join-Path $AddonDir "blender_mcp_addon.py"
$OrigBak = Join-Path $AddonDir "blender_mcp_addon.py.orig.bak"
$DllPath = Join-Path $AddonDir "bmcp_native.dll"
$GltfDest = Join-Path $AddonDir "modules\io_scene_gltf2"

if (Test-Path $OrigBak) {
    Copy-Item -LiteralPath $OrigBak -Destination $LiveAddon -Force
    Write-Host "Restored original addon from $OrigBak"
}
if (Test-Path $DllPath) {
    Remove-Item -LiteralPath $DllPath -Force
    Write-Host "Removed $DllPath"
}
if (Test-Path $GltfDest) {
    Remove-Item -LiteralPath $GltfDest -Recurse -Force
    Write-Host "Removed user-level io_scene_gltf2 override ($GltfDest)"
}
Write-Host "Reverted cleanly. Restart Blender $BlenderVersion to load stock addons."
