// Checks the generated tile_pattern_word (crate `tile_pattern`, built from the emitted
// out/tile_pattern.rs) against the test vectors of `lake exe generate vectors` (lines "g0 g1 w
// channels width scale amp word result", decimal), and against `native_word`, a native
// implementation written from the description of the model (64-bit offsets, `saturating_add`
// and `saturating_sub` on bytes, `max(1)` for the divisors), on 2^24 pseudo-random inputs from
// a splitmix64 sequence: half of them with small image dimensions (channels 0 to 4, width 0 to
// 69, scale 0 to 4) and a word index below 4096, the other half with any words.
//
// The generated tile_pattern_masked_word (crate `tile_pattern_masked`, from
// out/tile_pattern_masked.rs) is checked the same way against the vectors of `lake exe generate
// vectors-masked` (lines "g0 g1 w channels mask width scale amp word result") and against
// `native_masked_word` (the bytes of `native_word` where the channel c = b % channels satisfies
// c < 32 and bit c of mask is set, the bytes of `word` elsewhere) on 2^24 pseudo-random inputs
// (channels 0 to 63 for half of them); and, on 2^24 other inputs with the mask 0xFFFFFFFF and
// channels 0 to 32, against the generated tile_pattern_word.
//
// The generated tile_pattern_masked_pixel (crate `tile_pattern_pixel`, from
// out/tile_pattern_pixel.rs) is checked against the vectors of `lake exe generate vectors-pixel`
// (lines "g0 g1 x y mask scale amp pixel result") and against `native_pixel` (the four lanes of
// pixel, each moved by the pattern bit of the cell of (x, y) where bit j of mask is set) on 2^24
// pseudo-random inputs. Last, a host loop over the rows and pixels of an image (`host_pixels`:
// x and y from enumerate, the first min(channels, 4) bytes of each pixel in the low lanes,
// only those written back) is compared, byte for byte, with tile_pattern_masked_word called on
// every word of the same image (`host_words`, the image padded to a whole number of words), on
// HOST_IMAGES pseudo-random images: half of them of 3 or 4 channels, the rest of 1, 2, 5 or 6
// channels, any mask for at most 4 channels and a mask below 16 for 5 and 6; width 1 to 100,
// height 1 to 40, scale 0, 1, 2, 3, 4, 5, 7, 8, 16 or 1000. As a negative control, the host that
// passes (y, x) in place of (x, y) must differ on at least one of those images.
//
// Usage: vectors_cpu VECTORS_FILE MASKED_VECTORS_FILE PIXEL_VECTORS_FILE. Exit code 0 if every check passed, 1 if
// one failed, 2 on a usage or input error.
use std::process::exit;

use tile_pattern::tile_pattern_word;
use tile_pattern_masked::tile_pattern_masked_word;
use tile_pattern_pixel::tile_pattern_masked_pixel;

const NATIVE_COUNT: u64 = 1 << 24;
const HOST_IMAGES: u64 = 4000;

/// Bit `k` (0 to 63) of the 8x8 pattern: bit 31 - k of g0, or bit 63 - k of g1.
fn pattern_bit(g0: u32, g1: u32, k: u64) -> bool {
    let p = (u64::from(g0) << 32) | u64::from(g1);
    (p >> (63 - k)) & 1 == 1
}

fn native_word(g0: u32, g1: u32, w: u32, channels: u32, width: u32, scale: u32, amp: u32, word: u32) -> u32 {
    let (c, wd, s) = (u64::from(channels.max(1)), u64::from(width.max(1)), u64::from(scale.max(1)));
    let a = amp.to_le_bytes()[0];
    let mut bytes = word.to_le_bytes();
    for (j, v) in bytes.iter_mut().enumerate() {
        let b = (4 * u64::from(w) + j as u64) % (1 << 32);
        let pixel = b / c;
        let (x, y) = (pixel % wd, pixel / wd);
        let k = (x / s) % 8 + 8 * ((y / s) % 8);
        *v = if pattern_bit(g0, g1, k) { v.saturating_add(a) } else { v.saturating_sub(a) };
    }
    u32::from_le_bytes(bytes)
}

fn native_masked_word(g0: u32, g1: u32, w: u32, channels: u32, mask: u32, width: u32, scale: u32, amp: u32, word: u32) -> u32 {
    let moved = native_word(g0, g1, w, channels, width, scale, amp, word).to_le_bytes();
    let mut bytes = word.to_le_bytes();
    for (j, v) in bytes.iter_mut().enumerate() {
        let b = (4 * u64::from(w) + j as u64) % (1 << 32);
        let c = b % u64::from(channels.max(1));
        if c < 32 && (mask >> c) & 1 == 1 {
            *v = moved[j];
        }
    }
    u32::from_le_bytes(bytes)
}

/// The lines of a vectors file, each `n` decimal u32 fields.
fn read_vectors(path: &str, n: usize) -> Vec<Vec<u32>> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2);
    });
    let lines: Vec<Vec<u32>> = text
        .lines()
        .enumerate()
        .map(|(i, line)| {
            let f: Vec<u32> = line
                .split(' ')
                .map(|x| x.parse().unwrap_or_else(|_| {
                    eprintln!("{path} line {}: not a u32: {x}", i + 1);
                    exit(2);
                }))
                .collect();
            if f.len() != n {
                eprintln!("{path} line {}: expected {n} fields", i + 1);
                exit(2);
            }
            f
        })
        .collect();
    if lines.is_empty() {
        eprintln!("no vectors in {path}");
        exit(2);
    }
    lines
}

/// SplitMix64, to spread the inputs.
fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 4 {
        eprintln!("usage: vectors_cpu VECTORS_FILE MASKED_VECTORS_FILE PIXEL_VECTORS_FILE");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });
    let mut count = 0usize;
    for (n, line) in text.lines().enumerate() {
        let f: Vec<u32> = line
            .split(' ')
            .map(|x| x.parse().unwrap_or_else(|_| {
                eprintln!("line {}: not a u32: {x}", n + 1);
                exit(2);
            }))
            .collect();
        if f.len() != 9 {
            eprintln!("line {}: expected 9 fields", n + 1);
            exit(2);
        }
        let got = tile_pattern_word(f[0], f[1], f[2], f[3], f[4], f[5], f[6], f[7]);
        if got != f[8] {
            println!("line {}: {:?}: {got:#010x}, vector {:#010x}", n + 1, &f[..8], f[8]);
            exit(1);
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("reference vectors matched by tile_pattern_word: {count}");

    let mut mismatched = 0u64;
    let mut s = 0x5449_4c45_4350_5531u64;
    for i in 0..NATIVE_COUNT {
        let r0 = splitmix64(&mut s);
        let r1 = splitmix64(&mut s);
        let r2 = splitmix64(&mut s);
        let (g0, g1, amp, word) = (r0 as u32, (r0 >> 32) as u32, r1 as u32, (r1 >> 32) as u32);
        let (w, channels, width, scale) = if i % 2 == 0 {
            ((r2 as u32) % 4096, ((r2 >> 16) % 5) as u32, ((r2 >> 24) % 70) as u32, ((r2 >> 40) % 5) as u32)
        } else {
            let r3 = splitmix64(&mut s);
            (r2 as u32, (r2 >> 32) as u32, r3 as u32, (r3 >> 32) as u32)
        };
        let got = tile_pattern_word(g0, g1, w, channels, width, scale, amp, word);
        let want = native_word(g0, g1, w, channels, width, scale, amp, word);
        if got != want {
            if mismatched < 5 {
                println!("input {:?}: generated {got:#010x}, native {want:#010x}", [g0, g1, w, channels, width, scale, amp, word]);
            }
            mismatched += 1;
        }
    }
    println!("native comparison: {NATIVE_COUNT} inputs, {mismatched} mismatched");
    if mismatched != 0 {
        exit(1);
    }
    check_masked(&args[2]);
    check_pixel(&args[3]);
    check_host_loop();
}

fn check_masked(path: &str) {
    let vectors = read_vectors(path, 10);
    for (n, f) in vectors.iter().enumerate() {
        let got = tile_pattern_masked_word(f[0], f[1], f[2], f[3], f[4], f[5], f[6], f[7], f[8]);
        if got != f[9] {
            println!("{path} line {}: {:?}: {got:#010x}, vector {:#010x}", n + 1, &f[..9], f[9]);
            exit(1);
        }
    }
    println!("masked vectors matched by tile_pattern_masked_word: {}", vectors.len());

    let mut mismatched = 0u64;
    let mut all_ones_mismatched = 0u64;
    let mut s = 0x4d41_534b_4350_5531u64;
    for i in 0..NATIVE_COUNT {
        let r0 = splitmix64(&mut s);
        let r1 = splitmix64(&mut s);
        let r2 = splitmix64(&mut s);
        let r3 = splitmix64(&mut s);
        let (g0, g1, amp, word) = (r0 as u32, (r0 >> 32) as u32, r1 as u32, (r1 >> 32) as u32);
        let (w, channels, width, scale) = if i % 2 == 0 {
            ((r2 as u32) % 4096, ((r2 >> 16) % 64) as u32, ((r2 >> 24) % 70) as u32, ((r2 >> 40) % 5) as u32)
        } else {
            let r4 = splitmix64(&mut s);
            (r2 as u32, (r2 >> 32) as u32, r4 as u32, (r4 >> 32) as u32)
        };
        let mask = r3 as u32;
        let got = tile_pattern_masked_word(g0, g1, w, channels, mask, width, scale, amp, word);
        let want = native_masked_word(g0, g1, w, channels, mask, width, scale, amp, word);
        if got != want {
            if mismatched < 5 {
                println!("input {:?}: generated {got:#010x}, native {want:#010x}", [g0, g1, w, channels, mask, width, scale, amp, word]);
            }
            mismatched += 1;
        }
        // The mask all ones with at most 32 channels: the masked function is tile_pattern_word.
        let c32 = ((r3 >> 32) % 33) as u32;
        let masked = tile_pattern_masked_word(g0, g1, w, c32, u32::MAX, width, scale, amp, word);
        if masked != tile_pattern_word(g0, g1, w, c32, width, scale, amp, word) {
            all_ones_mismatched += 1;
        }
    }
    println!("masked native comparison: {NATIVE_COUNT} inputs, {mismatched} mismatched");
    println!("masked all ones against tile_pattern_word: {NATIVE_COUNT} inputs, {all_ones_mismatched} mismatched");
    if mismatched != 0 || all_ones_mismatched != 0 {
        exit(1);
    }
}

fn native_pixel(g0: u32, g1: u32, x: u32, y: u32, mask: u32, scale: u32, amp: u32, pixel: u32) -> u32 {
    let s = u64::from(scale.max(1));
    let k = (u64::from(x) / s) % 8 + 8 * ((u64::from(y) / s) % 8);
    let up = pattern_bit(g0, g1, k);
    let a = amp.to_le_bytes()[0];
    let mut lanes = pixel.to_le_bytes();
    for (j, v) in lanes.iter_mut().enumerate() {
        if (mask >> j) & 1 == 1 {
            *v = if up { v.saturating_add(a) } else { v.saturating_sub(a) };
        }
    }
    u32::from_le_bytes(lanes)
}

fn check_pixel(path: &str) {
    let vectors = read_vectors(path, 9);
    for (n, f) in vectors.iter().enumerate() {
        let got = tile_pattern_masked_pixel(f[0], f[1], f[2], f[3], f[4], f[5], f[6], f[7]);
        if got != f[8] {
            println!("{path} line {}: {:?}: {got:#010x}, vector {:#010x}", n + 1, &f[..8], f[8]);
            exit(1);
        }
    }
    println!("pixel vectors matched by tile_pattern_masked_pixel: {}", vectors.len());

    let mut mismatched = 0u64;
    let mut s = 0x5049_5845_4c43_5531u64;
    for i in 0..NATIVE_COUNT {
        let r0 = splitmix64(&mut s);
        let r1 = splitmix64(&mut s);
        let r2 = splitmix64(&mut s);
        let r3 = splitmix64(&mut s);
        let (g0, g1, amp, pixel) = (r0 as u32, (r0 >> 32) as u32, r1 as u32, (r1 >> 32) as u32);
        let (x, y, scale) = if i % 2 == 0 {
            ((r2 % 70) as u32, ((r2 >> 16) % 70) as u32, ((r2 >> 32) % 9) as u32)
        } else {
            (r2 as u32, (r2 >> 32) as u32, r3 as u32)
        };
        let mask = (r3 >> 32) as u32;
        let got = tile_pattern_masked_pixel(g0, g1, x, y, mask, scale, amp, pixel);
        let want = native_pixel(g0, g1, x, y, mask, scale, amp, pixel);
        if got != want {
            if mismatched < 5 {
                println!("input {:?}: generated {got:#010x}, native {want:#010x}", [g0, g1, x, y, mask, scale, amp, pixel]);
            }
            mismatched += 1;
        }
    }
    println!("pixel native comparison: {NATIVE_COUNT} inputs, {mismatched} mismatched");
    if mismatched != 0 {
        exit(1);
    }
}

/// The parameters of one image for the host-loop comparison.
struct Image {
    g0: u32,
    g1: u32,
    channels: usize,
    width: usize,
    mask: u32,
    scale: u32,
    amp: u32,
}

/// The host of the pixel function: x and y from enumerate, the first min(channels, 4) bytes of
/// each pixel in the low lanes, only those written back. `swap` passes (y, x) (negative control).
fn host_pixels(im: &Image, bytes: &mut [u8], swap: bool) {
    let n = im.channels.min(4);
    for (y, row) in bytes.chunks_exact_mut(im.width * im.channels).enumerate() {
        for (x, px) in row.chunks_exact_mut(im.channels).enumerate() {
            let mut lanes = [0u8; 4];
            lanes[..n].copy_from_slice(&px[..n]);
            let (cx, cy) = if swap { (y as u32, x as u32) } else { (x as u32, y as u32) };
            let out = tile_pattern_masked_pixel(im.g0, im.g1, cx, cy, im.mask, im.scale, im.amp, u32::from_le_bytes(lanes));
            px[..n].copy_from_slice(&out.to_le_bytes()[..n]);
        }
    }
}

/// The host of the word function: every word of the image padded to a whole number of words.
fn host_words(im: &Image, bytes: &[u8]) -> Vec<u8> {
    let mut padded = bytes.to_vec();
    padded.resize(bytes.len().div_ceil(4) * 4, 0);
    for (w, word) in padded.chunks_exact_mut(4).enumerate() {
        let v = u32::from_le_bytes([word[0], word[1], word[2], word[3]]);
        let out = tile_pattern_masked_word(im.g0, im.g1, w as u32, im.channels as u32, im.mask, im.width as u32, im.scale, im.amp, v);
        word.copy_from_slice(&out.to_le_bytes());
    }
    padded.truncate(bytes.len());
    padded
}

fn check_host_loop() {
    const SCALES: [u32; 10] = [0, 1, 2, 3, 4, 5, 7, 8, 16, 1000];
    const FEW: [usize; 4] = [1, 2, 5, 6];
    let mut s = 0x484f_5354_4c4f_4f50u64;
    let mut differing = 0u64;
    let mut swapped_differing = 0u64;
    let mut bytes_compared = 0u64;
    for i in 0..HOST_IMAGES {
        let r0 = splitmix64(&mut s);
        let r1 = splitmix64(&mut s);
        let r2 = splitmix64(&mut s);
        let channels = if i % 2 == 0 { 3 + (r1 % 2) as usize } else { FEW[(r1 % 4) as usize] };
        let mask = match (r1 >> 8) % 5 {
            0 => 0b100,
            1 => 0b111,
            2 => 0b1111,
            3 => 0,
            _ => (r2 >> 32) as u32,
        };
        let im = Image {
            g0: r0 as u32,
            g1: (r0 >> 32) as u32,
            channels,
            width: 1 + ((r1 >> 16) % 100) as usize,
            mask: if channels > 4 { mask & 15 } else { mask },
            scale: SCALES[((r1 >> 24) % 10) as usize],
            amp: ((r1 >> 32) % 256) as u32,
        };
        let height = 1 + ((r1 >> 48) % 40) as usize;
        let mut img = vec![0u8; im.width * height * channels];
        let mut t = r2;
        for b in img.iter_mut() {
            *b = splitmix64(&mut t) as u8;
        }
        let want = host_words(&im, &img);
        let mut got = img.clone();
        host_pixels(&im, &mut got, false);
        if got != want {
            if differing < 5 {
                println!("image {i}: channels {channels}, width {}, height {height}, mask {:#x}, scale {}: the host loop differs from the word function", im.width, im.mask, im.scale);
            }
            differing += 1;
        }
        let mut swapped = img.clone();
        host_pixels(&im, &mut swapped, true);
        swapped_differing += u64::from(swapped != want);
        bytes_compared += img.len() as u64;
    }
    println!("host loop against tile_pattern_masked_word: {HOST_IMAGES} images, {bytes_compared} bytes, {differing} differing images");
    println!("negative control, host passing (y, x): {swapped_differing} of {HOST_IMAGES} images differ");
    if differing != 0 || swapped_differing == 0 {
        exit(1);
    }
}
