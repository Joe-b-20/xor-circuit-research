// pyrandom.hpp -- bit-exact C++17 emulation of CPython 3.12 `random.Random`.
//
// Every method consumes MT19937 output exactly as CPython does, so a native
// search loop driven by this class follows the same trajectory as the Python
// reference implementation given the same seed / state.
//
// Sources replicated:
//   * Modules/_randommodule.c  : init_genrand, init_by_array, seed(int),
//                                random(), getrandbits(k), getstate/setstate.
//   * Lib/random.py (3.12)     : _randbelow_with_getrandbits, randrange,
//                                randint, shuffle, choice, sample (no counts).
//
// Verified against CPython 3.12.3 by tests/test_pyrandom.py.
//
// Mapping to Python:
//   seed_u64(s)               rng.seed(s)  /  random.Random(s), 0 <= s < 2**64
//   seed_from_python_int_words(w, n)
//                             rng.seed(abs(x)) where w[] are the 32-bit chunks
//                             of |x|, least significant first (any width).
//   setstate(mt, index)       rng.setstate((3, tuple(mt) + (index,), None))
//   getstate(mt, index)       st = rng.getstate()[1]; mt = st[:624]; index = st[624]
//   genrand32()               rng.getrandbits(32)
//   random()                  rng.random()
//   getrandbits(k), 1<=k<=64  rng.getrandbits(k)
//   randbelow(n), n >= 1      rng._randbelow(n)
//   randrange(stop)           rng.randrange(stop)
//   randrange(start, stop)    rng.randrange(start, stop)
//   randint(a, b)             rng.randint(a, b)
//   shuffle(v)                rng.shuffle(v)
//   choice(v)                 rng.choice(v)
//   sample(v, k)              rng.sample(v, k)
//
// Errors: where Python raises ValueError/IndexError (empty range, empty
// sequence for choice, k > len for sample, bad getrandbits width, bad
// setstate index), this class throws std::invalid_argument /
// std::out_of_range *before* consuming any random numbers -- the same as
// Python, which also validates before drawing.
//
// Limitation: Python ints are unbounded. randrange/randint widths are
// computed exactly in 64-bit unsigned arithmetic; the one case that cannot
// be represented (randint(INT64_MIN, INT64_MAX), width 2**64) throws
// std::out_of_range instead of drawing.
#pragma once

#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <unordered_set>
#include <utility>
#include <vector>

namespace xf {

class PyRandom {
public:
    static constexpr int N = 624;
    static constexpr int M = 397;

    // Unseeded: state is all zeros with index N. A seed*/setstate call must
    // precede use (all-zero MT state produces only zeros).
    PyRandom() : index_(N) {
        for (int i = 0; i < N; ++i) mt_[i] = 0;
    }

    // ---------------------------------------------------------------- seeding

    // == random.Random(s) for a Python int 0 <= s < 2**64.
    void seed_u64(uint64_t s) {
        uint32_t key[2] = {static_cast<uint32_t>(s), static_cast<uint32_t>(s >> 32)};
        // CPython: keyused = bits == 0 ? 1 : (bits - 1) / 32 + 1
        size_t n = (s >> 32) ? 2 : 1;
        init_by_array(key, n);
    }

    // == rng.seed(x) for an arbitrary-width Python int x, given the 32-bit
    // chunks of abs(x), least significant first. High zero words are ignored
    // (CPython uses the bit length); a zero value (or n == 0) uses key [0].
    void seed_from_python_int_words(const uint32_t* words, size_t n) {
        while (n > 0 && words[n - 1] == 0) --n;
        if (n == 0) {
            uint32_t zero = 0;
            init_by_array(&zero, 1);
        } else {
            init_by_array(words, n);
        }
    }

    // Python: rng.setstate((3, tuple(mt) + (index,), None)); 0 <= index <= 624.
    void setstate(const uint32_t mt[N], int index) {
        if (index < 0 || index > N) throw std::invalid_argument("PyRandom::setstate: invalid state index");
        for (int i = 0; i < N; ++i) mt_[i] = mt[i];
        index_ = index;
    }

    void getstate(uint32_t mt[N], int& index) const {
        for (int i = 0; i < N; ++i) mt[i] = mt_[i];
        index = index_;
    }

    // ------------------------------------------------------------ primitives

    // genrand_uint32 (== getrandbits(32)).
    inline uint32_t genrand32() {
        if (index_ >= N) regenerate();
        uint32_t y = mt_[index_++];
        y ^= (y >> 11);
        y ^= (y << 7) & 0x9d2c5680U;
        y ^= (y << 15) & 0xefc60000U;
        y ^= (y >> 18);
        return y;
    }

    // random_random: 53-bit double from two draws (a first, then b).
    inline double random() {
        uint32_t a = genrand32() >> 5;
        uint32_t b = genrand32() >> 6;
        return (a * 67108864.0 + b) * (1.0 / 9007199254740992.0);
    }

    // _random_Random_getrandbits_impl for 1 <= k <= 64. Words are produced
    // least significant first; the final (most significant) word is
    // right-shifted to keep only its remaining bits.
    inline uint64_t getrandbits(int k) {
        if (k <= 32) {
            if (k < 1) throw std::invalid_argument("PyRandom::getrandbits: k must be in 1..64");
            return genrand32() >> (32 - k);
        }
        if (k > 64) throw std::invalid_argument("PyRandom::getrandbits: k must be in 1..64");
        uint64_t lo = genrand32();
        uint64_t hi = genrand32() >> (64 - k);
        return lo | (hi << 32);
    }

    // Random._randbelow_with_getrandbits(n), n >= 1.
    inline uint64_t randbelow(uint64_t n) {
        if (n == 0) throw std::invalid_argument("PyRandom::randbelow: n must be >= 1");
        int k = bit_length(n);
        uint64_t r = getrandbits(k);
        while (r >= n) r = getrandbits(k);
        return r;
    }

    // ------------------------------------------------------- integer ranges

    // randrange(stop): ValueError unless stop > 0.
    int64_t randrange(int64_t stop) {
        if (stop <= 0) throw std::invalid_argument("PyRandom::randrange: empty range");
        return static_cast<int64_t>(randbelow(static_cast<uint64_t>(stop)));
    }

    // randrange(start, stop) == start + _randbelow(stop - start).
    int64_t randrange(int64_t start, int64_t stop) {
        if (stop <= start) throw std::invalid_argument("PyRandom::randrange: empty range");
        uint64_t width = static_cast<uint64_t>(stop) - static_cast<uint64_t>(start);  // exact, < 2**64
        return static_cast<int64_t>(static_cast<uint64_t>(start) + randbelow(width));
    }

    // randint(a, b) == randrange(a, b + 1), with b + 1 computed as a Python int.
    int64_t randint(int64_t a, int64_t b) {
        if (b < a) throw std::invalid_argument("PyRandom::randint: empty range");
        uint64_t width_minus_1 = static_cast<uint64_t>(b) - static_cast<uint64_t>(a);
        if (width_minus_1 == UINT64_MAX)
            throw std::out_of_range("PyRandom::randint: width 2**64 not representable");
        return static_cast<int64_t>(static_cast<uint64_t>(a) + randbelow(width_minus_1 + 1));
    }

    // ------------------------------------------------------------ sequences

    // Random.shuffle: for i in reversed(range(1, len(x))): j = _randbelow(i+1); swap.
    template <class T>
    void shuffle(std::vector<T>& x) {
        using std::swap;
        for (size_t i = x.size(); i-- > 1;) {
            size_t j = static_cast<size_t>(randbelow(static_cast<uint64_t>(i) + 1));
            swap(x[i], x[j]);
        }
    }

    // Random.choice: seq[_randbelow(len(seq))]; IndexError on empty.
    template <class T>
    const T& choice(const std::vector<T>& x) {
        if (x.empty()) throw std::out_of_range("PyRandom::choice: empty sequence");
        return x[static_cast<size_t>(randbelow(static_cast<uint64_t>(x.size())))];
    }

    // Python 3.12 sample()'s branch threshold:
    //   setsize = 21; if k > 5: setsize += 4 ** ceil(log(k * 3, 4))
    // math.log(x, 4) is computed by CPython as log(x) / log(4.0) in double
    // (glibc log, same as here). Saturates at UINT64_MAX (any n <= that).
    static uint64_t sample_setsize(uint64_t k) {
        uint64_t setsize = 21;
        if (k > 5) {
            double x3;
            if (k <= UINT64_MAX / 3) {
                x3 = static_cast<double>(k * 3);  // int -> float, round-half-even
            } else {
                x3 = static_cast<double>(static_cast<unsigned __int128>(k) * 3u);
            }
            double e = std::ceil(std::log(x3) / std::log(4.0));
            if (e >= 32.0) return UINT64_MAX;  // 4**32 + 21 exceeds any uint64 n
            setsize += uint64_t(1) << (2 * static_cast<int>(e));
        }
        return setsize;
    }

    // Random.sample(population, k) (no counts). Both branches exact:
    //   pool method        if n <= setsize
    //   selected-set method otherwise
    template <class T>
    std::vector<T> sample(const std::vector<T>& population, size_t k) {
        const size_t n = population.size();
        if (k > n) throw std::invalid_argument("PyRandom::sample: sample larger than population");
        std::vector<T> result;
        result.reserve(k);
        if (static_cast<uint64_t>(n) <= sample_setsize(k)) {
            std::vector<size_t> pool(n);  // indices; Python copies the items
            for (size_t i = 0; i < n; ++i) pool[i] = i;
            for (size_t i = 0; i < k; ++i) {
                size_t j = static_cast<size_t>(randbelow(static_cast<uint64_t>(n - i)));
                result.push_back(population[pool[j]]);
                pool[j] = pool[n - i - 1];
            }
        } else {
            std::unordered_set<uint64_t> selected;
            selected.reserve(k * 2 + 1);
            for (size_t i = 0; i < k; ++i) {
                uint64_t j = randbelow(static_cast<uint64_t>(n));
                while (selected.count(j)) j = randbelow(static_cast<uint64_t>(n));
                selected.insert(j);
                result.push_back(population[static_cast<size_t>(j)]);
            }
        }
        return result;
    }

    static int bit_length(uint64_t n) {
        return n ? 64 - __builtin_clzll(n) : 0;
    }

private:
    uint32_t mt_[N];
    int index_;

    // init_genrand(s) from _randommodule.c.
    void init_genrand(uint32_t s) {
        mt_[0] = s;
        for (int i = 1; i < N; ++i)
            mt_[i] = 1812433253U * (mt_[i - 1] ^ (mt_[i - 1] >> 30)) + static_cast<uint32_t>(i);
        index_ = N;
    }

    // The state init_genrand(19650218) leaves (the start of every init_by_array), computed
    // once: it is a constant, and recomputing it was a third of the cost of each seeding.
    static const uint32_t* genrand_19650218() {
        struct Table {
            uint32_t mt[N];
            Table() {
                mt[0] = 19650218U;
                for (int i = 1; i < N; ++i)
                    mt[i] = 1812433253U * (mt[i - 1] ^ (mt[i - 1] >> 30)) + static_cast<uint32_t>(i);
            }
        };
        static const Table t;
        return t.mt;
    }

    // init_by_array(init_key, key_length) from _randommodule.c.
    void init_by_array(const uint32_t* init_key, size_t key_length) {
        std::memcpy(mt_, genrand_19650218(), sizeof(mt_));  // == init_genrand(19650218U)
        index_ = N;
        size_t i = 1, j = 0;
        size_t k = (static_cast<size_t>(N) > key_length ? static_cast<size_t>(N) : key_length);
        for (; k; --k) {
            mt_[i] = (mt_[i] ^ ((mt_[i - 1] ^ (mt_[i - 1] >> 30)) * 1664525U))
                     + init_key[j] + static_cast<uint32_t>(j);  // non linear
            ++i; ++j;
            if (i >= static_cast<size_t>(N)) { mt_[0] = mt_[N - 1]; i = 1; }
            if (j >= key_length) j = 0;
        }
        for (k = N - 1; k; --k) {
            mt_[i] = (mt_[i] ^ ((mt_[i - 1] ^ (mt_[i - 1] >> 30)) * 1566083941U))
                     - static_cast<uint32_t>(i);  // non linear
            ++i;
            if (i >= static_cast<size_t>(N)) { mt_[0] = mt_[N - 1]; i = 1; }
        }
        mt_[0] = 0x80000000U;  // MSB is 1; assuring non-zero initial array
        // index_ stays N (set by init_genrand)
    }

    // Bulk regeneration of the whole 624-word block (genrand_uint32's refill).
    void regenerate() {
        constexpr uint32_t UPPER = 0x80000000U, LOWER = 0x7fffffffU, MATRIX_A = 0x9908b0dfU;
        int kk = 0;
        uint32_t y;
        for (; kk < N - M; ++kk) {
            y = (mt_[kk] & UPPER) | (mt_[kk + 1] & LOWER);
            mt_[kk] = mt_[kk + M] ^ (y >> 1) ^ ((y & 1U) ? MATRIX_A : 0U);
        }
        for (; kk < N - 1; ++kk) {
            y = (mt_[kk] & UPPER) | (mt_[kk + 1] & LOWER);
            mt_[kk] = mt_[kk + (M - N)] ^ (y >> 1) ^ ((y & 1U) ? MATRIX_A : 0U);
        }
        y = (mt_[N - 1] & UPPER) | (mt_[0] & LOWER);
        mt_[N - 1] = mt_[M - 1] ^ (y >> 1) ^ ((y & 1U) ? MATRIX_A : 0U);
        index_ = 0;
    }
};

}  // namespace xf
