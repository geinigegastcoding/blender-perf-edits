# SPDX-FileCopyrightText: 2018-2022 The glTF-Blender-IO authors
#
# SPDX-License-Identifier: Apache-2.0

import bpy
import numpy as np
from ....cache import cached
from ...keyframes import Keyframe
from ..sampling_cache import get_cache_data


@cached
def gather_object_sampled_keyframes(
        obj_uuid: str,
        channel: str,
        action_name: str,
        slot_identifier: str,
        node_channel_is_animated: bool,
        export_settings
):

    start_frame = export_settings['ranges'][obj_uuid][action_name]['start']
    end_frame = export_settings['ranges'][obj_uuid][action_name]['end']
    step = export_settings['gltf_frame_step']

    if start_frame > end_frame:
        return None

    frames, locs, rots, scales = get_cache_data.get_decomposed_series(
        'matrix',
        obj_uuid,
        None,
        action_name,
        start_frame,
        end_frame,
        step,
        slot_identifier,
        export_settings,
    )

    if len(frames) == 0:
        # For example, option CROP negative frames, but all are negatives
        return None

    chan_vals = locs if channel == "location" else (rots if channel == "rotation_quaternion" else scales)
    render = bpy.context.scene.render
    fps = render.fps * render.fps_base

    def _is_const():
        return bool(np.all((chan_vals.max(axis=0) - chan_vals.min(axis=0)) < 0.0001))

    def _build_keyframes(indices=None):
        if indices is None:
            kfs = []
            for f, val in zip(frames.tolist(), chan_vals.tolist()):
                key = Keyframe(None, f, channel, fps=fps)
                key.value_total = val
                kfs.append(key)
            return kfs
        kfs = []
        for idx in indices:
            key = Keyframe(None, float(frames[idx]), channel, fps=fps)
            key.value_total = chan_vals[idx].tolist()
            kfs.append(key)
        return kfs

    if not export_settings['gltf_optimize_animation']:
        # For objects, if all values are the same, keeping only if changing values, or if user want to keep data
        if node_channel_is_animated is True:
            return _build_keyframes()  # Always keeping
        else:
            # baked object
            if export_settings['gltf_optimize_animation_keep_object'] is False:
                # Not keeping if not changing property
                return None if _is_const() else _build_keyframes()
            else:
                # Keep data, as requested by user. We keep all samples, as user don't want to optimize
                return _build_keyframes()

    else:

        # For objects, if all values are the same, we keep only first and last
        cst = _is_const()
        if node_channel_is_animated is True:
            if cst and len(frames) >= 2:
                return _build_keyframes((0, -1))
            return _build_keyframes()
        else:
            # baked object
            # Not keeping if not changing property if user decided to not keep
            if export_settings['gltf_optimize_animation_keep_object'] is False:
                return None if cst else _build_keyframes()
            else:
                # Keep at least 2 keyframes if data are not changing
                if cst and len(frames) >= 2:
                    return _build_keyframes((0, -1))
                return _build_keyframes()


def fcurve_is_constant(keyframes):
    arr = np.asarray([k._raw_value for k in keyframes], dtype=np.float64)
    return bool(np.all((arr.max(axis=0) - arr.min(axis=0)) < 0.0001))
