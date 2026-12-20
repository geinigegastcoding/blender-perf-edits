# SPDX-FileCopyrightText: 2018-2021 The glTF-Blender-IO authors
#
# SPDX-License-Identifier: Apache-2.0

import bpy
import numpy as np
from mathutils import Vector

from ...io.imp.user_extensions import import_user_extensions
from ...io.imp.gltf2_io_binary import BinaryData
from ..com.gltf2_blender_math import scale_rot_swap_matrix
from .animation_utils import make_fcurve, get_or_create_action_and_slot
from .vnode import VNode


def _quat_left_mat(q):
    w, x, y, z = q[0], q[1], q[2], q[3]
    return np.array((
        (w, -x, -y, -z),
        (x,  w, -z,  y),
        (y,  z,  w, -x),
        (z, -y,  x,  w),
    ), dtype=np.float64)


def _quat_right_mat(q):
    w, x, y, z = q[0], q[1], q[2], q[3]
    return np.array((
        (w, -x, -y, -z),
        (x,  w,  z, -y),
        (y, -z,  w,  x),
        (z,  y, -x,  w),
    ), dtype=np.float64)


class BlenderNodeAnim():
    """Blender Object Animation."""
    def __new__(cls, *args, **kwargs):
        raise RuntimeError("%s should not be instantiated" % cls)

    @staticmethod
    def anim(gltf, anim_idx, node_idx):
        """Manage animation targeting a node's TRS."""
        animation = gltf.data.animations[anim_idx]
        node = gltf.data.nodes[node_idx]

        if anim_idx not in node.animations.keys():
            return

        for channel_idx in node.animations[anim_idx]:
            channel = animation.channels[channel_idx]
            if channel.target.path not in ['translation', 'rotation', 'scale', 'pointer']:
                continue

            if channel.target.path == "pointer" and channel.target.extensions is None:
                continue

            if channel.target.path == "pointer" and (
                    "KHR_animation_pointer" not in channel.target.extensions or "pointer" not in channel.target.extensions["KHR_animation_pointer"]):
                continue

            if channel.target.path == "pointer":
                pointer_tab = channel.target.extensions["KHR_animation_pointer"]["pointer"].split("/")
                if not (
                    len(pointer_tab) >= 4 and pointer_tab[1] == "nodes" and pointer_tab[3] in [
                        "translation",
                        "rotation",
                        "scale"]):
                    continue

            BlenderNodeAnim.do_channel(gltf, anim_idx, node_idx, channel)

    @staticmethod
    def do_channel(gltf, anim_idx, node_idx, channel):
        animation = gltf.data.animations[anim_idx]
        vnode = gltf.vnodes[node_idx]
        path = channel.target.path

        if path == "pointer":
            path = channel.target.extensions["KHR_animation_pointer"]["pointer"].split("/")[3]

        import_user_extensions('gather_import_animation_channel_before_hook', gltf, animation, vnode, path, channel)

        action, slot = get_or_create_action_and_slot(gltf, node_idx, anim_idx, path)

        keys = BinaryData.decode_accessor(gltf, animation.samplers[channel.sampler].input)
        values = BinaryData.decode_accessor(gltf, animation.samplers[channel.sampler].output)
        keys = keys.reshape(-1)

        if animation.samplers[channel.sampler].interpolation == "CUBICSPLINE":
            # TODO manage tangent?
            values = values[1::3]

        # Convert the curve from glTF to Blender using vectorized NumPy operations.
        n_keys = len(keys)
        values_arr = np.array(values, dtype=np.float64, copy=True)

        if path == "translation":
            blender_path = "location"
            group_name = "Object Transforms"
            num_components = 3
            if n_keys > 0:
                gltf.locs_batch_gltf_to_blender(values_arr)
                ra = vnode.rotation_after
                if ra.w != 1.0 or ra.x != 0.0 or ra.y != 0.0 or ra.z != 0.0:
                    values_arr = values_arr @ np.asarray(ra.to_matrix(), dtype=np.float64).T

        elif path == "rotation":
            blender_path = "rotation_quaternion"
            group_name = "Object Transforms"
            num_components = 4
            if n_keys > 0:
                values_arr = gltf.quaternions_batch_gltf_to_blender(values_arr)

        elif path == "scale":
            blender_path = "scale"
            group_name = "Object Transforms"
            num_components = 3
            if n_keys > 0:
                gltf.scales_batch_gltf_to_blender(values_arr)
                m_scale = np.asarray(scale_rot_swap_matrix(vnode.rotation_before), dtype=np.float64)
                values_arr = values_arr @ m_scale.T

        # Objects parented to a bone are translated to the bone tip by default.
        # Correct for this by translating backwards from the tip to the root.
        if vnode.type == VNode.Object and path == "translation":
            if vnode.parent is not None and gltf.vnodes[vnode.parent].type == VNode.Bone:
                if n_keys > 0:
                    values_arr[:, 1] -= gltf.vnodes[vnode.parent].bone_length

        if vnode.type == VNode.Bone:
            # Need to animate the pose bone when the node is a bone.
            group_name = vnode.blender_bone_name
            blender_path = 'pose.bones["%s"].%s' % (
                bpy.utils.escape_identifier(vnode.blender_bone_name),
                blender_path
            )

            # We have the final TRS of the bone in values. We need to give
            # the TRS of the pose bone though, which is relative to the edit
            # bone.
            #
            #     Final = EditBone * PoseBone
            #   where
            #     Final =    Trans[ft] Rot[fr] Scale[fs]
            #     EditBone = Trans[et] Rot[er]
            #     PoseBone = Trans[pt] Rot[pr] Scale[ps]
            #
            # Solving for PoseBone gives
            #
            #     pt = Rot[er^{-1}] (ft - et)
            #     pr = er^{-1} fr
            #     ps = fs

            if path == 'translation' and n_keys > 0:
                edit_trans, edit_rot = vnode.editbone_trans, vnode.editbone_rot
                edit_rot_inv = edit_rot.conjugated()
                values_arr -= np.asarray(edit_trans, dtype=np.float64)
                values_arr = values_arr @ np.asarray(edit_rot_inv.to_matrix(), dtype=np.float64).T

            elif path == 'rotation' and n_keys > 0:
                left_q = vnode.editbone_rot.conjugated() @ vnode.rotation_after
                right_q = vnode.rotation_before
                m_comb = _quat_left_mat(left_q).T @ _quat_right_mat(right_q).T
                values_arr = values_arr @ m_comb

            elif path == 'scale':
                pass  # no change needed
        elif path == 'rotation' and n_keys > 0:
            left_q = vnode.rotation_after
            right_q = vnode.rotation_before
            if (left_q.w != 1.0 or left_q.x != 0.0 or left_q.y != 0.0 or left_q.z != 0.0 or
                    right_q.w != 1.0 or right_q.x != 0.0 or right_q.y != 0.0 or right_q.z != 0.0):
                m_comb = _quat_left_mat(left_q).T @ _quat_right_mat(right_q).T
                values_arr = values_arr @ m_comb

        # To ensure rotations always take the shortest path, we flip
        # adjacent antipodal quaternions.
        if path == 'rotation' and n_keys > 1:
            dots = np.einsum('ij,ij->i', values_arr[:-1], values_arr[1:])
            if np.any(dots < 0.0):
                flips = np.cumprod(np.where(dots < 0.0, -1.0, 1.0))
                values_arr[1:] *= flips[:, None]

        fps = (bpy.context.scene.render.fps * bpy.context.scene.render.fps_base)

        coords = np.empty((n_keys, 2), dtype=np.float32)
        if n_keys > 0:
            coords[:, 0] = keys * fps
        coords_flat = coords.ravel()

        interpolation = animation.samplers[channel.sampler].interpolation
        for i in range(0, num_components):
            if n_keys > 0:
                coords[:, 1] = values_arr[:, i]
            make_fcurve(
                action,
                slot,
                coords_flat,
                data_path=blender_path,
                index=i,
                group_name=group_name,
                interpolation=interpolation,
            )

        import_user_extensions('gather_import_animation_channel_after_hook',
                               gltf, animation, vnode, path, channel, action)
