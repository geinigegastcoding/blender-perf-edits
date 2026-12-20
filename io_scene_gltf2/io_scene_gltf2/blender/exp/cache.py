# SPDX-FileCopyrightText: 2018-2021 The glTF-Blender-IO authors
#
# SPDX-License-Identifier: Apache-2.0

import functools


def cached_by_key(key):
    """
    Decorates functions whose result should be cached. Use it like:
        @cached_by_key(key=...)
        def func(..., export_settings):
            ...
    The decorated function, func, must always take an "export_settings" arg
    (the cache is stored here).
    The key argument to the decorator is a function that computes the key to
    cache on. It is passed all the arguments to func.
    """
    def inner(func):
        @functools.wraps(func)
        def wrapper_cached(*args, **kwargs):
            if kwargs.get("export_settings"):
                export_settings = kwargs["export_settings"]
            else:
                export_settings = args[-1]

            cache_key = key(*args, **kwargs)

            # invalidate cache if export settings have changed
            if not hasattr(func, "__export_settings") or export_settings != func.__export_settings:
                func.__cache = {}
                func.__export_settings = export_settings
            # use or fill cache
            if cache_key in func.__cache:
                return func.__cache[cache_key]
            else:
                result = func(*args, **kwargs)
                func.__cache[cache_key] = result
                return result

        return wrapper_cached

    return inner


def default_key(*args, **kwargs):
    """
    Default cache key for @cached functions.
    Cache on all arguments (except export_settings).
    """
    assert len(args) >= 2 and 0 <= len(kwargs) <= 1, "Wrong signature for cached function"
    cache_key_args = args
    # make a shallow copy of the keyword arguments so that 'export_settings' can be removed
    cache_key_kwargs = dict(kwargs)
    if kwargs.get("export_settings"):
        del cache_key_kwargs["export_settings"]
    else:
        cache_key_args = args[:-1]

    cache_key = ()
    for i in cache_key_args:
        cache_key += (i,)
    for i in cache_key_kwargs.values():
        cache_key += (i,)

    return cache_key


def cached(func):
    return cached_by_key(key=default_key)(func)


def _is_driver_baking(val):
    tab = val.split("_")
    if len(tab) < 2:
        return False

    if tab[0] != tab[1]:
        return False

    return True


def datacache(func):

    def reset_all_cache():
        func.__cache = {}
        func.__decomp_cache = {}

    func.reset_cache = reset_all_cache

    def _ensure_slot_dict(path, obj_uuid, bone, action_name, current_frame, step, slot_identifier, export_settings):
        cache = getattr(func, "__cache", None)
        if cache is None:
            func.reset_cache()
            cache = func.__cache

        # object is not cached yet
        if obj_uuid not in cache:
            result = func(path, obj_uuid, bone, action_name, current_frame, step, slot_identifier, export_settings)
            func.__cache = result
            return result[obj_uuid][action_name][slot_identifier][path][bone]
        obj_cache = cache[obj_uuid]
        # object is in cache, but not this action
        if action_name not in obj_cache:
            result = func(path, obj_uuid, bone, action_name, current_frame, step, slot_identifier, export_settings,
                          only_gather_provided=True)
            cache.update(result)
            return result[obj_uuid][action_name][slot_identifier][path][bone]
        act_cache = obj_cache[action_name]
        # object and action are in cache, but not this slot
        if slot_identifier not in act_cache:
            if slot_identifier is None and (action_name == obj_uuid or _is_driver_baking(action_name)):
                if len(act_cache) > 0:
                    first_key = next(iter(act_cache))
                    return act_cache[first_key][path][bone]
            else:
                result = func(path, obj_uuid, bone, action_name, current_frame, step, slot_identifier, export_settings,
                              only_gather_provided=True)
                cache.update(result)
                return result[obj_uuid][action_name][slot_identifier][path][bone]
        # all is already cached
        return act_cache[slot_identifier][path][bone]

    @functools.wraps(func)
    def wrapper_objectcache(*args, **kwargs):
        return _ensure_slot_dict(*args)[args[4]]

    def get_series(path, obj_uuid, bone, action_name, current_frame, step, slot_identifier, export_settings):
        return _ensure_slot_dict(path, obj_uuid, bone, action_name, current_frame, step, slot_identifier, export_settings)

    def get_decomposed_series(path, obj_uuid, bone, action_name, start_frame, end_frame, step, slot_identifier, export_settings):
        decomp_cache = getattr(func, "__decomp_cache", None)
        if decomp_cache is None:
            func.__decomp_cache = {}
            decomp_cache = func.__decomp_cache
        dkey = (path, obj_uuid, bone, action_name, start_frame, end_frame, step, slot_identifier)
        cached_trs = decomp_cache.get(dkey)
        if cached_trs is not None:
            return cached_trs
        frame_map = _ensure_slot_dict(path, obj_uuid, bone, action_name, start_frame, step, slot_identifier, export_settings)
        frames = []
        locs = []
        rots = []
        scales = []
        frame = start_frame
        f_app = frames.append
        l_app = locs.append
        r_app = rots.append
        s_app = scales.append
        while frame <= end_frame:
            t, r, s = frame_map[frame].decompose()
            f_app(frame)
            l_app((t.x, t.y, t.z))
            r_app((r.w, r.x, r.y, r.z))
            s_app((s.x, s.y, s.z))
            frame += step
        if frames:
            import numpy as _np
            cached_trs = (
                _np.array(frames, dtype=_np.float64),
                _np.array(locs, dtype=_np.float64),
                _np.array(rots, dtype=_np.float64),
                _np.array(scales, dtype=_np.float64),
            )
        else:
            import numpy as _np
            cached_trs = (
                _np.empty(0, dtype=_np.float64),
                _np.empty((0, 3), dtype=_np.float64),
                _np.empty((0, 4), dtype=_np.float64),
                _np.empty((0, 3), dtype=_np.float64),
            )
        decomp_cache[dkey] = cached_trs
        return cached_trs

    wrapper_objectcache.get_series = get_series
    wrapper_objectcache.get_decomposed_series = get_decomposed_series
    return wrapper_objectcache


# TODO: replace "cached" with "unique" in all cases where the caching is functional and not only for performance reasons
call_or_fetch = cached
unique = cached


def skdriverdiscovercache(func):

    def reset_cache_skdriverdiscovercache():
        func.__current_armature_uuid = None
        func.__skdriverdiscover = {}

    func.reset_cache = reset_cache_skdriverdiscovercache

    @functools.wraps(func)
    def wrapper_skdriverdiscover(*args, **kwargs):

        # 0 : armature_uuid
        # 1 : export_settings

        cache_key_args = args
        cache_key_args = args[:-1]

        if not hasattr(func, "__current_armature_uuid") or func.__current_armature_uuid is None:
            func.reset_cache()

        if cache_key_args[0] != func.__current_armature_uuid:
            result = func(*args)
            func.__skdriverdiscover[cache_key_args[0]] = result
            func.__current_armature_uuid = cache_key_args[0]
            return result
        else:
            return func.__skdriverdiscover[cache_key_args[0]]
    return wrapper_skdriverdiscover
