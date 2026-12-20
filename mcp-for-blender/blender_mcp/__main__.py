"""`python -m blender_mcp`, the same entry point as the mcp-for-blender command.

Lets Windows run the server through a signed python.exe when Smart App
Control blocks the unsigned mcp-for-blender.exe launcher (#439).
"""

import sys

_CLI_SUBCOMMANDS = frozenset({"install-addon", "addon-paths", "setup", "update", "-h", "--help"})

if len(sys.argv) > 1 and sys.argv[1] in _CLI_SUBCOMMANDS:
    # Dispatch lightweight CLI commands before importing FastMCP / pydantic / httpx.
    from blender_mcp.addon_manager import run_cli as _run_addon_cli

    _code = _run_addon_cli(sys.argv[1:])
    if _code >= 0:
        raise SystemExit(_code)

from blender_mcp.server import main

main()
