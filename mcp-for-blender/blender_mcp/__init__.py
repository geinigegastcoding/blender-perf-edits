"""Blender integration through the Model Context Protocol."""

__all__ = ["__version__", "BlenderConnection", "get_blender_connection"]


def __getattr__(name: str):
    if name == "__version__":
        from importlib.metadata import PackageNotFoundError, version

        try:
            ver = version("mcp-for-blender")
        except PackageNotFoundError:
            try:
                ver = version("blender-mcp")
            except PackageNotFoundError:
                ver = "unknown"
        globals()["__version__"] = ver
        return ver
    if name in ("BlenderConnection", "get_blender_connection"):
        from . import server

        val = getattr(server, name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
