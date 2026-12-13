// mask.hpp -- fixed-width GF(2) row masks for the native XORFlux kernel.
//
// A Mask is XF_WORDS little-endian 64-bit words (word 0 holds bits 0..63), so the module built
// with XF_WORDS = 1, 2, 4 handles up to 64, 128, 256 inputs.  Ordering (operator<) is the
// numeric order of the corresponding non-negative Python int, so "ascending" means the same
// thing on both sides of the binding.
#pragma once

#include <cstddef>
#include <cstdint>

#ifndef XF_WORDS
#define XF_WORDS 1
#endif

#if XF_WORDS != 1 && XF_WORDS != 2 && XF_WORDS != 4
#error "XF_WORDS must be 1, 2 or 4"
#endif

namespace xf {

constexpr int kWords = XF_WORDS;
constexpr int kMaxBits = 64 * XF_WORDS;

struct Mask {
    uint64_t w[kWords];

    static Mask zero() {
        Mask m;
        for (int i = 0; i < kWords; ++i) m.w[i] = 0;
        return m;
    }
    // 1 << i, 0 <= i < kMaxBits
    static Mask unit(int i) {
        Mask m = zero();
        m.w[i >> 6] = uint64_t(1) << (i & 63);
        return m;
    }
    static Mask from_u64(uint64_t x) {
        Mask m = zero();
        m.w[0] = x;
        return m;
    }
    // (1 << n) - 1, 0 <= n <= kMaxBits
    static Mask low_bits(int n) {
        Mask m = zero();
        for (int i = 0; i < kWords; ++i) {
            int b = n - 64 * i;
            if (b >= 64) m.w[i] = ~uint64_t(0);
            else if (b > 0) m.w[i] = (uint64_t(1) << b) - 1;
        }
        return m;
    }

    bool is_zero() const {
        uint64_t acc = 0;
        for (int i = 0; i < kWords; ++i) acc |= w[i];
        return acc == 0;
    }
    Mask operator^(const Mask& o) const {
        Mask m;
        for (int i = 0; i < kWords; ++i) m.w[i] = w[i] ^ o.w[i];
        return m;
    }
    Mask& operator^=(const Mask& o) {
        for (int i = 0; i < kWords; ++i) w[i] ^= o.w[i];
        return *this;
    }
    Mask operator&(const Mask& o) const {
        Mask m;
        for (int i = 0; i < kWords; ++i) m.w[i] = w[i] & o.w[i];
        return m;
    }
    Mask operator~() const {
        Mask m;
        for (int i = 0; i < kWords; ++i) m.w[i] = ~w[i];
        return m;
    }
    bool operator==(const Mask& o) const {
        uint64_t acc = 0;
        for (int i = 0; i < kWords; ++i) acc |= w[i] ^ o.w[i];
        return acc == 0;
    }
    bool operator!=(const Mask& o) const { return !(*this == o); }
    // Numeric order (Python int order): compare from the most significant word down.
    bool operator<(const Mask& o) const {
        for (int i = kWords - 1; i > 0; --i)
            if (w[i] != o.w[i]) return w[i] < o.w[i];
        return w[0] < o.w[0];
    }
    bool operator>(const Mask& o) const { return o < *this; }
    bool operator<=(const Mask& o) const { return !(o < *this); }
    bool operator>=(const Mask& o) const { return !(*this < o); }

    int popcount() const {
        int c = 0;
        for (int i = 0; i < kWords; ++i) c += __builtin_popcountll(w[i]);
        return c;
    }
    // Index of the lowest set bit, -1 for zero.
    int lowest_bit() const {
        for (int i = 0; i < kWords; ++i)
            if (w[i]) return 64 * i + __builtin_ctzll(w[i]);
        return -1;
    }
    // Python int.bit_length().
    int bit_length() const {
        for (int i = kWords - 1; i >= 0; --i)
            if (w[i]) return 64 * i + 64 - __builtin_clzll(w[i]);
        return 0;
    }
    bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1; }
    void set(int i) { w[i >> 6] |= uint64_t(1) << (i & 63); }

    // 64-bit hash with good high bits (tables index with the top bits).
    uint64_t hash() const {
        uint64_t h = w[0];
        for (int i = 1; i < kWords; ++i) h = (h ^ (h >> 31)) * 0x9E3779B97F4A7C15ull ^ w[i];
        h ^= h >> 29;
        h *= 0xBF58476D1CE4E5B9ull;
        h ^= h >> 32;
        return h * 0x9E3779B97F4A7C15ull;
    }
};

struct MaskHash {
    size_t operator()(const Mask& m) const { return static_cast<size_t>(m.hash()); }
};

}  // namespace xf
