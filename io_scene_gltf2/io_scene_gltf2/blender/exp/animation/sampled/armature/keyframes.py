# SPDX-FileCopyrightText: 2018-2022 The glTF-Blender-IO authors
#
# SPDX-License-Identifier: Apache-2.0

import typing
import bpy
import numpy as np
from ....cache import cached
from ...keyframes import Keyframe
from ..sampling_cache import get_cache_data


def gather_bone_sampled_raw_series(
        armature_uuid: str,
        bone: str,
        channel: str,
        action_name: str,
        slot_identifier: str,
        node_channel_is_animated: bool,
        export_settings,
):
    """Return pruned (frames_f64, values_f64) NumPy arrays without allocating Keyframe objects."""
    start_frame = export_settings['ranges'][armature_uuid][action_name]['start']
    end_frame = export_settings['ranges'][armature_uuid][action_name]['end']
    step = export_settings['gltf_frame_step']

    if start_frame > end_frame:
        return None

    frames, locs, rots, scales = get_cache_data.get_decomposed_series(
        'bone',
        armature_uuid,
        bone,
        action_name,
        start_frame,
        end_frame,
        step,
        slot_identifier,
        export_settings,
    )

    n = len(frames)
    if n == 0:
        return None

    chan_vals = locs if channel == "location" else (rots if channel == "rotation_quaternion" else scales)

    def _is_const():
        return bool(np.all((chan_vals.max(axis=0) - chan_vals.min(axis=0)) < 0.0001))

    if not export_settings['gltf_optimize_animation']:
        if node_channel_is_animated is True:
            return frames, chan_vals
        if export_settings['gltf_optimize_animation_keep_armature'] is False:
            return None if _is_const() else (frames, chan_vals)
        return frames, chan_vals

    cst = _is_const()
    if node_channel_is_animated is True:
        if cst and n >= 2:
            return frames[[0, -1]], chan_vals[[0, -1]]
        return frames, chan_vals

    if export_settings['gltf_optimize_animation_keep_armature'] is False:
        return None if cst else (frames, chan_vals)
    if cst and n >= 2:
        return frames[[0, -1]], chan_vals[[0, -1]]
    return frames, chan_vals


@cached
def gather_bone_sampled_keyframes(
        armature_uuid: str,
        bone: str,
        channel: str,
        action_name: str,
        slot_identifier: str,
        node_channel_is_animated: bool,
        export_settings
) -> typing.List[Keyframe]:

    res = gather_bone_sampled_raw_series(
        armature_uuid,
        bone,
        channel,
        action_name,
        slot_identifier,
        node_channel_is_animated,
        export_settings,
    )
    if res is None:
        return None
    frames, chan_vals = res
    render = bpy.context.scene.render
    fps = render.fps * render.fps_base
    kfs = []
    for f, val in zip(frames.tolist(), chan_vals.tolist()):
        key = Keyframe(None, f, channel, fps=fps)
        key.value_total = val
        kfs.append(key)
    return kfs


def fcurve_is_constant(keyframes):
    arr = np.asarray([k._raw_value for k in keyframes], dtype=np.float64)
    return bool(np.all((arr.max(axis=0) - arr.min(axis=0)) < 0.0001))
