
use std::slice;
use rayon::prelude::*;
use crc32fast::Hasher as Crc32;
use simd_adler32::Adler32;
use flate2::{Compress, Compression, FlushCompress, Status};

fn write_chunk(out: &mut Vec<u8>, tag: &[u8; 4], data: &[u8]) {
    out.extend_from_slice(&(data.len() as u32).to_be_bytes());
    out.extend_from_slice(tag);
    out.extend_from_slice(data);
    let mut crc = Crc32::new();
    crc.update(tag);
    crc.update(data);
    out.extend_from_slice(&crc.finalize().to_be_bytes());
}

fn adler32_combine(adler1: u32, adler2: u32, len2: usize) -> u32 {
    const BASE: u64 = 65521;
    let rem = (len2 as u64) % BASE;
    let mut sum1 = (adler1 & 0xffff) as u64;
    let mut sum2 = (rem * sum1) % BASE;
    sum1 += ((adler2 & 0xffff) as u64) + BASE - 1;
    sum2 += (((adler1 >> 16) & 0xffff) as u64) + (((adler2 >> 16) & 0xffff) as u64) + BASE - rem;
    if sum1 >= BASE { sum1 -= BASE; }
    if sum1 >= BASE { sum1 -= BASE; }
    if sum2 >= (BASE << 1) { sum2 -= BASE << 1; }
    if sum2 >= BASE { sum2 -= BASE; }
    ((sum2 << 16) | sum1) as u32
}

fn compress_raw_deflate_all(raw: &[u8], is_last: bool) -> Vec<u8> {
    let mut comp = Compress::new(Compression::fast(), false);
    let mut out = Vec::with_capacity(raw.len() + (raw.len() >> 3) + 128);
    let flush = if is_last { FlushCompress::Finish } else { FlushCompress::Sync };
    let mut in_pos: usize = 0;
    let mut buf = [0u8; 16384];
    // Fast single-shot path into preallocated vec
    let cap = raw.len() + (raw.len() >> 3) + 128;
    out.resize(cap, 0);
    let prev_in = comp.total_in() as usize;
    let prev_out = comp.total_out() as usize;
    match comp.compress(raw, &mut out, flush) {
        Ok(Status::StreamEnd) if is_last => {
            let written = (comp.total_out() as usize) - prev_out;
            out.truncate(written);
            return out;
        }
        Ok(Status::Ok) | Ok(Status::BufError) => {
            let consumed = (comp.total_in() as usize) - prev_in;
            let written = (comp.total_out() as usize) - prev_out;
            out.truncate(written);
            in_pos = consumed;
            if !is_last && in_pos == raw.len() && written < cap {
                return out;
            }
        }
        _ => {
            out.clear();
        }
    }
    // Drain any remainder safely
    loop {
        let b_in = comp.total_in() as usize;
        let b_out = comp.total_out() as usize;
        let st = comp.compress(&raw[in_pos..], &mut buf, flush);
        let d_in = (comp.total_in() as usize) - b_in;
        let d_out = (comp.total_out() as usize) - b_out;
        in_pos += d_in;
        if d_out > 0 {
            out.extend_from_slice(&buf[..d_out]);
        }
        match st {
            Ok(Status::StreamEnd) => break,
            Ok(Status::Ok) => {
                if !is_last && in_pos == raw.len() && d_out < buf.len() {
                    break;
                }
            }
            Ok(Status::BufError) => {
                if d_in == 0 && d_out == 0 {
                    break;
                }
            }
            Err(_) => break,
        }
    }
    out
}

fn compress_strip_zlib_rs(
    pixels: &[u8],
    w: usize,
    h: usize,
    ch: usize,
    flip_y: bool,
    y0: usize,
    y1: usize,
    is_last: bool,
) -> (Vec<u8>, u32, usize) {
    let row_bytes = w * ch;
    let stride_out = row_bytes + 1;
    let n_rows = y1 - y0;
    let mut raw = vec![0u8; n_rows * stride_out];

    for (i, y) in (y0..y1).enumerate() {
        let src_y = if flip_y { h - 1 - y } else { y };
        let src = &pixels[src_y * row_bytes..(src_y + 1) * row_bytes];
        let dst = &mut raw[i * stride_out..(i + 1) * stride_out];
        dst[0] = 1; // PNG Sub filter
        let d = &mut dst[1..];
        d[..ch].copy_from_slice(&src[..ch]);
        for k in ch..row_bytes {
            d[k] = src[k].wrapping_sub(src[k - ch]);
        }
    }

    let mut adl = Adler32::new();
    adl.write(&raw);
    let adler_val = adl.finish();
    let out = compress_raw_deflate_all(&raw, is_last);
    (out, adler_val, raw.len())
}

fn encode_png_impl(pixels: &[u8], w: usize, h: usize, ch: usize, flip_y: bool) -> Vec<u8> {
    let color_type: u8 = if ch == 3 { 2 } else { 6 };
    let mut ihdr = [0u8; 13];
    ihdr[0..4].copy_from_slice(&(w as u32).to_be_bytes());
    ihdr[4..8].copy_from_slice(&(h as u32).to_be_bytes());
    ihdr[8] = 8;
    ihdr[9] = color_type;

    let n_px = w.saturating_mul(h);
    let n_strips = if n_px < 32768 || h < 8 { 1 } else if n_px < 200000 { 4 } else { 8 };
    let rows_per = (h + n_strips - 1) / n_strips;
    let ranges: Vec<(usize, usize)> = (0..n_strips)
        .map(|i| (i * rows_per, ((i + 1) * rows_per).min(h)))
        .filter(|(a, b)| a < b)
        .collect();
    let last_idx = ranges.len() - 1;
    let results: Vec<(Vec<u8>, u32, usize)> = if ranges.len() == 1 {
        let (a, b) = ranges[0];
        vec![compress_strip_zlib_rs(pixels, w, h, ch, flip_y, a, b, true)]
    } else {
        ranges.par_iter().enumerate().map(|(idx, &(a, b))| {
            compress_strip_zlib_rs(pixels, w, h, ch, flip_y, a, b, idx == last_idx)
        }).collect()
    };
    let total_comp: usize = results.iter().map(|r| r.0.len()).sum();
    let mut idat = Vec::with_capacity(2 + total_comp + 4);
    idat.extend_from_slice(&[0x78, 0x01]);
    let mut combined = 1u32;
    for (chunk, adl, ulen) in results {
        idat.extend_from_slice(&chunk);
        combined = adler32_combine(combined, adl, ulen);
    }
    idat.extend_from_slice(&combined.to_be_bytes());

    let mut png = Vec::with_capacity(8 + 25 + 12 + idat.len() + 12);
    png.extend_from_slice(b"\x89PNG\r\n\x1a\n");
    write_chunk(&mut png, b"IHDR", &ihdr);
    write_chunk(&mut png, b"IDAT", &idat);
    write_chunk(&mut png, b"IEND", &[]);
    png
}

#[no_mangle]
pub extern "C" fn bmcp_encode_png(
    pixels: *const u8,
    w: u32,
    h: u32,
    ch: u32,
    flip_y: u32,
    out_buf: *mut u8,
    out_cap: usize,
    out_len: *mut usize,
) -> i32 {
    if pixels.is_null() || out_len.is_null() || (ch != 3 && ch != 4) || w == 0 || h == 0 {
        return -1;
    }
    let n = match (w as usize).checked_mul(h as usize).and_then(|v| v.checked_mul(ch as usize)) {
        Some(v) => v,
        None => return -1,
    };
    let pix = unsafe { slice::from_raw_parts(pixels, n) };
    let png = encode_png_impl(pix, w as usize, h as usize, ch as usize, flip_y != 0);
    unsafe { *out_len = png.len(); }
    if out_buf.is_null() || png.len() > out_cap {
        return -2;
    }
    unsafe { std::ptr::copy_nonoverlapping(png.as_ptr(), out_buf, png.len()); }
    0
}

#[no_mangle]
pub extern "C" fn bmcp_write_png_file(
    path_ptr: *const u8,
    path_len: usize,
    pixels: *const u8,
    w: u32,
    h: u32,
    ch: u32,
    flip_y: u32,
) -> i32 {
    if path_ptr.is_null() || pixels.is_null() || (ch != 3 && ch != 4) || w == 0 || h == 0 {
        return -1;
    }
    let path_bytes = unsafe { slice::from_raw_parts(path_ptr, path_len) };
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return -3,
    };
    let n = match (w as usize).checked_mul(h as usize).and_then(|v| v.checked_mul(ch as usize)) {
        Some(v) => v,
        None => return -1,
    };
    let pix = unsafe { slice::from_raw_parts(pixels, n) };
    let png = encode_png_impl(pix, w as usize, h as usize, ch as usize, flip_y != 0);
    match std::fs::write(path_str, &png) {
        Ok(_) => png.len() as i32,
        Err(_) => -4,
    }
}

#[no_mangle]
pub extern "C" fn bmcp_zlib_compress(
    src: *const u8,
    src_len: usize,
    level: i32,
    dst: *mut u8,
    dst_cap: usize,
    dst_len: *mut usize,
) -> i32 {
    if (src.is_null() && src_len > 0) || dst.is_null() || dst_len.is_null() {
        return -1;
    }
    let inp = if src_len == 0 { &[] } else { unsafe { slice::from_raw_parts(src, src_len) } };
    let out = unsafe { slice::from_raw_parts_mut(dst, dst_cap) };
    let lvl = level.clamp(0, 9) as u32;
    let mut comp = Compress::new(Compression::new(lvl), true);
    match comp.compress(inp, out, FlushCompress::Finish) {
        Ok(Status::StreamEnd) => {
            unsafe { *dst_len = comp.total_out() as usize; }
            0
        }
        _ => -2,
    }
}
