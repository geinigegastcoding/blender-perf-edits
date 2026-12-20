# SPDX-FileCopyrightText: 2018-2022 The glTF-Blender-IO authors
#
# SPDX-License-Identifier: Apache-2.0

import bpy
import mathutils
import numpy as np
from ......io.com import gltf2_io
from ......io.exp.user_extensions import export_user_extensions
from ......io.com import constants as gltf2_io_constants
from ......io.exp import binary_data as gltf2_io_binary_data
from ......io.exp.meshopt import MeshoptEncoder
from .....com import gltf2_blender_math
from ....accessors import gather_accessor
from ....cache import cached
from ....tree import VExportNode
from .keyframes import gather_bone_sampled_keyframes, gather_bone_sampled_raw_series


@cached
def gather_bone_sampled_animation_sampler(
        armature_uuid: str,
        bone: str,
        channel: str,
        action_name: str,
        slot_identifier: str,
        node_channel_is_animated: bool,
        node_channel_interpolation: str,
        export_settings
):

    pose_bone = export_settings['vtree'].nodes[armature_uuid].blender_object.pose.bones[bone]

    raw_series = gather_bone_sampled_raw_series(
        armature_uuid,
        bone,
        channel,
        action_name,
        slot_identifier,
        node_channel_is_animated,
        export_settings)

    if raw_series is None:
        # After check, no need to animate this node for this channel
        return None

    frames_arr, raw_vals = raw_series
    input, output = __convert_raw_series(armature_uuid, bone, channel, frames_arr, raw_vals, action_name, export_settings)

    n_kfs = len(frames_arr)
    if n_kfs > 2:
        interp = "STEP" if node_channel_interpolation == "STEP" else export_settings['gltf_sampling_interpolation_fallback']
    elif n_kfs == 1:
        if node_channel_is_animated is False:
            interp = "STEP"
        elif node_channel_interpolation == "CUBICSPLINE":
            interp = export_settings['gltf_sampling_interpolation_fallback']
        else:
            interp = node_channel_interpolation
    else:
        if node_channel_is_animated is False:
            interp = "STEP"
        elif np.array_equal(raw_vals[0], raw_vals[1]):
            interp = "STEP"
        else:
            interp = export_settings['gltf_sampling_interpolation_fallback']

    sampler = gltf2_io.AnimationSampler(
        extensions=None,
        extras=None,
        input=input,
        interpolation=interp,
        output=output)

    export_user_extensions('gather_animation_sampler_hook',
                           export_settings,
                           sampler,
                           export_settings['vtree'].nodes[armature_uuid].blender_object,
                           pose_bone,
                           action_name,
                           node_channel_is_animated)

    return sampler


def __convert_raw_series(armature_uuid, bone_name, channel, frames_arr, raw_vals, action_name, export_settings):
    render = bpy.context.scene.render
    fps = render.fps * render.fps_base
    if armature_uuid in export_settings['slide'] and action_name in export_settings['slide'][armature_uuid]:
        slide_val = export_settings['slide'][armature_uuid][action_name]
        times_f64 = (frames_arr - slide_val) / fps
    else:
        times_f64 = frames_arr / fps

    n_kfs = len(times_f64)
    times_f32 = times_f64.astype(np.float32)

    binary_data = gltf2_io_binary_data.BinaryData(times_f32.tobytes())
    if export_settings['gltf_meshopt_compression']:
        compressed_time, filter = MeshoptEncoder.encode_attribute(
            'TIME', times_f32, 4, export_settings)
        binary_data.set_extension(export_settings['gltf_meshopt_extension'], {
            'buffer': compressed_time,
            'byteOffset': None,
            'byteLength': len(compressed_time),
            'byteStride': 4,
            'count': n_kfs,
            'mode': 'ATTRIBUTES',
            'filter': filter
        })

    input = gather_accessor(
        binary_data,
        gltf2_io_constants.ComponentType.Float,
        n_kfs,
        (float(times_f64.max()),),
        (float(times_f64.min()),),
        gltf2_io_constants.DataType.Scalar,
        None,
        export_settings)

    is_yup = export_settings['gltf_yup']
    vtree_nodes = export_settings['vtree'].nodes
    bone = vtree_nodes[armature_uuid].blender_object.pose.bones[bone_name]

    if bone.parent is None:
        axis_basis_change = mathutils.Matrix.Identity(4)
        if is_yup:
            axis_basis_change = mathutils.Matrix(
                ((1.0, 0.0, 0.0, 0.0),
                 (0.0, 0.0, 1.0, 0.0),
                 (0.0, -1.0, 0.0, 0.0),
                 (0.0, 0.0, 0.0, 1.0)))
        transform = axis_basis_change @ bone.bone.matrix_local
    else:
        parent_uuid = vtree_nodes[vtree_nodes[armature_uuid].bones[bone.name]].parent_uuid
        if parent_uuid is not None and vtree_nodes[parent_uuid].blender_type == VExportNode.BONE:
            blender_bone_parent = vtree_nodes[parent_uuid].blender_bone
            transform = (
                blender_bone_parent.bone.matrix_local.inverted_safe() @
                bone.bone.matrix_local
            )
        else:
            if is_yup:
                transform = mathutils.Matrix(
                    ((1.0, 0.0, 0.0, 0.0),
                     (0.0, 0.0, 1.0, 0.0),
                     (0.0, -1.0, 0.0, 0.0),
                     (0.0, 0.0, 0.0, 1.0)))
            else:
                transform = mathutils.Matrix.Identity(4)

    values_arr = None
    if n_kfs > 0:
        if channel == "location":
            m = np.asarray(transform, dtype=np.float64)
            values_arr = (raw_vals @ m[:3, :3].T + m[:3, 3]).astype(np.float32)
        elif channel == "rotation_quaternion":
            r3 = np.asarray(transform.to_3x3(), dtype=np.float64)
            if np.linalg.det(r3) > 0.0 and np.allclose(r3.T @ r3, np.eye(3), atol=1e-5):
                raw_q = raw_vals.copy()
                norms = np.linalg.norm(raw_q, axis=1, keepdims=True)
                np.divide(raw_q, norms, out=raw_q, where=norms != 0.0)
                tq = transform.to_quaternion()
                w, x, y, z = tq[0], tq[1], tq[2], tq[3]
                m_left_t = np.array((
                    ( w,  x,  y,  z),
                    (-x,  w,  z, -y),
                    (-y, -z,  w,  x),
                    (-z,  y, -x,  w),
                ), dtype=np.float64)
                qs = raw_q @ m_left_t
                values_arr = np.empty((n_kfs, 4), dtype=np.float32)
                values_arr[:, 0:3] = qs[:, 1:4]
                values_arr[:, 3] = qs[:, 0]
        elif channel == "scale":
            m3 = np.asarray(transform.to_3x3(), dtype=np.float64)
            if np.linalg.det(m3) > 0.0 and np.all(raw_vals > 0.0):
                col_norms = np.linalg.norm(m3, axis=0)
                values_arr = (raw_vals * col_norms).astype(np.float32)

    component_type = gltf2_io_constants.ComponentType.Float
    if values_arr is not None:
        num_components = values_arr.shape[1]
        data_type = gltf2_io_constants.DataType.vec_type_from_num(num_components)
        binary_values = gltf2_io_binary_data.BinaryData(values_arr.tobytes())
        value_count = n_kfs
    else:
        target_datapath = "pose.bones['" + bone_name + "']." + channel
        values = []
        for row in raw_vals.tolist():
            mv = gltf2_blender_math.list_to_mathutils(row, channel)
            value = gltf2_blender_math.transform(mv, target_datapath, transform, False)
            values += gltf2_blender_math.mathutils_to_gltf(value)
        num_components = raw_vals.shape[1]
        data_type = gltf2_io_constants.DataType.vec_type_from_num(num_components)
        binary_values = gltf2_io_binary_data.BinaryData.from_list(values, component_type)
        value_count = len(values) // num_components
        values_arr = np.array(values, dtype=np.float32).reshape(-1, num_components)

    output_normalized = None
    if export_settings['gltf_meshopt_compression']:
        compressed_type = {
            'location': 'POSITION',
            'rotation_quaternion': 'ROTATION',
            'scale': 'SCALE',
        }.get(channel, None)
        byteStride = {
            'location': 12,
            'rotation_quaternion': 8,
            'scale': 12,
        }.get(channel, None)
        if compressed_type is not None:
            compressed_values, filter = MeshoptEncoder.encode_attribute(
                compressed_type, values_arr, byteStride, export_settings)
            if filter == 'QUATERNION':
                component_type = gltf2_io_constants.ComponentType.Short
                output_normalized = True
            binary_values.set_extension(export_settings['gltf_meshopt_extension'], {
                'buffer': compressed_values,
                'byteOffset': None,
                'byteLength': len(compressed_values),
                'count': value_count,
                'byteStride': byteStride,
                'mode': 'ATTRIBUTES',
                'filter': filter
            })
        else:
            export_settings['log'].warning(
                f"Meshopt compression for channel {channel} is not supported, skipping compression for this channel")

    output = gather_accessor(
        binary_values,
        component_type,
        value_count,
        None,
        None,
        data_type,
        output_normalized,
        export_settings)
    return input, output


@cached
def __gather_keyframes(
        armature_uuid: str,
        bone: str,
        channel: str,
        action_name: str,
        slot_identifier: str,
        node_channel_is_animated: bool,
        export_settings
):

    keyframes = gather_bone_sampled_keyframes(
        armature_uuid,
        bone,
        channel,
        action_name,
        slot_identifier,
        node_channel_is_animated,
        export_settings
    )

    if keyframes is None:
        # After check, no need to animation this node
        return None

    return keyframes


def __convert_keyframes(armature_uuid, bone_name, channel, keyframes, action_name, export_settings):

    # Sliding can come from:
    # - option SLIDE for negative frames
    # - option to start animation at frame 0 for looping
    render = bpy.context.scene.render
    fps = render.fps * render.fps_base
    if armature_uuid in export_settings['slide'] and action_name in export_settings['slide'][armature_uuid]:
        slide_val = export_settings['slide'][armature_uuid][action_name]
        for k in keyframes:
            k.frame -= slide_val
            k.seconds = k.frame / fps

    n_kfs = len(keyframes)
    times_f64 = np.fromiter((k.seconds for k in keyframes), dtype=np.float64, count=n_kfs)
    times_f32 = times_f64.astype(np.float32)

    binary_data = gltf2_io_binary_data.BinaryData(times_f32.tobytes())
    if export_settings['gltf_meshopt_compression']:
        compressed_time, filter = MeshoptEncoder.encode_attribute(
            'TIME', times_f32, 4, export_settings)
        binary_data.set_extension(export_settings['gltf_meshopt_extension'], {
            'buffer': compressed_time,  # to be filled in later by the exporter, use data in placeholder for now
            'byteOffset': None,  # to be filled in later by the exporter
            'byteLength': len(compressed_time),
            'byteStride': 4,
            'count': n_kfs,
            'mode': 'ATTRIBUTES',
            'filter': filter
        })

    input = gather_accessor(
        binary_data,
        gltf2_io_constants.ComponentType.Float,
        n_kfs,
        (float(times_f64.max()),),
        (float(times_f64.min()),),
        gltf2_io_constants.DataType.Scalar,
        None,
        export_settings)

    is_yup = export_settings['gltf_yup']

    bone = export_settings['vtree'].nodes[armature_uuid].blender_object.pose.bones[bone_name]
    target_datapath = "pose.bones['" + bone_name + "']." + channel

    if bone.parent is None:
        # bone at root of armature
        axis_basis_change = mathutils.Matrix.Identity(4)
        if is_yup:
            axis_basis_change = mathutils.Matrix(
                ((1.0, 0.0, 0.0, 0.0),
                    (0.0, 0.0, 1.0, 0.0),
                    (0.0, -1.0, 0.0, 0.0),
                    (0.0, 0.0, 0.0, 1.0)))
        correction_matrix_local = axis_basis_change @ bone.bone.matrix_local
    else:
        # Bone is not at root of armature
        # There are 2 cases :
        parent_uuid = export_settings['vtree'].nodes[export_settings['vtree']
                                                     .nodes[armature_uuid].bones[bone.name]].parent_uuid
        if parent_uuid is not None and export_settings['vtree'].nodes[parent_uuid].blender_type == VExportNode.BONE:
            # export bone is not at root of armature neither
            blender_bone_parent = export_settings['vtree'].nodes[parent_uuid].blender_bone
            correction_matrix_local = (
                blender_bone_parent.bone.matrix_local.inverted_safe() @
                bone.bone.matrix_local
            )
        else:
            # exported bone (after filter) is at root of armature
            axis_basis_change = mathutils.Matrix.Identity(4)
            if is_yup:
                axis_basis_change = mathutils.Matrix(
                    ((1.0, 0.0, 0.0, 0.0),
                     (0.0, 0.0, 1.0, 0.0),
                     (0.0, -1.0, 0.0, 0.0),
                     (0.0, 0.0, 0.0, 1.0)))
            correction_matrix_local = axis_basis_change
    transform = correction_matrix_local

    # Fast vectorized NumPy path for sampled keyframes (no cubic tangents).
    has_tangents = any(k.in_tangent is not None or k.out_tangent is not None for k in keyframes)
    values_arr = None
    if not has_tangents and n_kfs > 0 and channel in ("location", "rotation_quaternion", "scale"):
        raw = np.asarray([k._raw_value for k in keyframes], dtype=np.float64)
        if channel == "location":
            m = np.asarray(transform, dtype=np.float64)
            values_arr = (raw @ m[:3, :3].T + m[:3, 3]).astype(np.float32)
        elif channel == "rotation_quaternion":
            r3 = np.asarray(transform.to_3x3(), dtype=np.float64)
            if np.linalg.det(r3) > 0.0 and np.allclose(r3.T @ r3, np.eye(3), atol=1e-5):
                norms = np.linalg.norm(raw, axis=1, keepdims=True)
                np.divide(raw, norms, out=raw, where=norms != 0.0)
                tq = transform.to_quaternion()
                w, x, y, z = tq[0], tq[1], tq[2], tq[3]
                m_left_t = np.array((
                    ( w,  x,  y,  z),
                    (-x,  w,  z, -y),
                    (-y, -z,  w,  x),
                    (-z,  y, -x,  w),
                ), dtype=np.float64)
                qs = raw @ m_left_t
                values_arr = np.empty((n_kfs, 4), dtype=np.float32)
                values_arr[:, 0:3] = qs[:, 1:4]
                values_arr[:, 3] = qs[:, 0]
        elif channel == "scale":
            m3 = np.asarray(transform.to_3x3(), dtype=np.float64)
            det_m3 = np.linalg.det(m3)
            if det_m3 > 0.0 and np.all(raw > 0.0):
                col_norms = np.linalg.norm(m3, axis=0)
                values_arr = (raw * col_norms).astype(np.float32)

    component_type = gltf2_io_constants.ComponentType.Float
    if values_arr is not None:
        num_components = values_arr.shape[1]
        data_type = gltf2_io_constants.DataType.vec_type_from_num(num_components)
        binary_values = gltf2_io_binary_data.BinaryData(values_arr.tobytes())
        value_count = n_kfs
    else:
        values = []
        for keyframe in keyframes:
            # Transform the data and build gltf control points
            value = gltf2_blender_math.transform(keyframe.value, target_datapath, transform, False)
            keyframe_value = gltf2_blender_math.mathutils_to_gltf(value)

            if keyframe.in_tangent is not None:
                # we can directly transform the tangent as it currently is represented by a control point
                in_tangent = gltf2_blender_math.transform(keyframe.in_tangent, target_datapath, transform, False)

                # the tangent in glTF is relative to the keyframe value and uses seconds
                if not isinstance(value, list):
                    in_tangent = fps * (in_tangent - value)
                else:
                    in_tangent = [fps * (in_tangent[i] - value[i]) for i in range(len(value))]
                keyframe_value = gltf2_blender_math.mathutils_to_gltf(in_tangent) + keyframe_value  # append

            if keyframe.out_tangent is not None:
                # we can directly transform the tangent as it currently is represented by a control point
                out_tangent = gltf2_blender_math.transform(keyframe.out_tangent, target_datapath, transform, False)

                # the tangent in glTF is relative to the keyframe value and uses seconds
                if not isinstance(value, list):
                    out_tangent = fps * (out_tangent - value)
                else:
                    out_tangent = [fps * (out_tangent[i] - value[i]) for i in range(len(value))]
                keyframe_value = keyframe_value + gltf2_blender_math.mathutils_to_gltf(out_tangent)  # append

            values += keyframe_value

        # store the keyframe data in a binary buffer
        data_type = gltf2_io_constants.DataType.vec_type_from_num(len(keyframes[0].value))
        num_components = gltf2_io_constants.DataType.num_elements(data_type)
        binary_values = gltf2_io_binary_data.BinaryData.from_list(values, component_type)
        value_count = len(values) // num_components
    output_normalized = None

    if export_settings['gltf_meshopt_compression']:

        compressed_type = {
            'location': 'POSITION',
            'rotation_quaternion': 'ROTATION',
            'scale': 'SCALE',
        }.get(channel, None)

        byteStride = {
            'location': 12,
            'rotation_quaternion': 8,
            'scale': 12,
        }.get(channel, None)

        if compressed_type is not None:
            meshopt_arr = values_arr if values_arr is not None else np.array(
                values, dtype=np.float32).reshape(-1, num_components)
            compressed_values, filter = MeshoptEncoder.encode_attribute(
                compressed_type, meshopt_arr, byteStride, export_settings)

            if filter == 'QUATERNION':
                component_type = gltf2_io_constants.ComponentType.Short
                output_normalized = True
            else:
                output_normalized = None

            binary_values.set_extension(export_settings['gltf_meshopt_extension'], {
                'buffer': compressed_values,  # to be filled in later by the exporter, use data in placeholder for now
                'byteOffset': None,  # to be filled in later by the exporter
                'byteLength': len(compressed_values),
                'count': value_count,
                'byteStride': byteStride,
                'mode': 'ATTRIBUTES',
                'filter': filter
            })

        else:
            export_settings['log'].warning(
                f"Meshopt compression for channel {channel} is not supported, skipping compression for this channel")

    output = gather_accessor(
        binary_values,
        component_type,
        value_count,
        None,
        None,
        data_type,
        output_normalized,
        export_settings)

    return input, output


def __gather_interpolation(node_channel_is_animated, node_channel_interpolation, keyframes, export_settings):

    if len(keyframes) > 2:
        # keep STEP as STEP, other become the interpolation chosen by the user
        return {
            "STEP": "STEP"
        }.get(node_channel_interpolation, export_settings['gltf_sampling_interpolation_fallback'])
    elif len(keyframes) == 1:
        if node_channel_is_animated is False:
            return "STEP"
        elif node_channel_interpolation == "CUBICSPLINE":
            # We can't have a single keyframe with CUBICSPLINE
            return export_settings['gltf_sampling_interpolation_fallback']
        else:
            return node_channel_interpolation
    else:
        # If we only have 2 keyframes, set interpolation to STEP if baked
        if node_channel_is_animated is False:
            # baked => We have first and last keyframe
            return "STEP"
        else:
            if keyframes[0].value == keyframes[1].value:
                return "STEP"
            else:
                return export_settings['gltf_sampling_interpolation_fallback']
