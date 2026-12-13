// Test driver for pyrandom.hpp. Reads whitespace-separated operations from
// stdin and prints one output line per operation (driven by test_pyrandom.py).
//
// Ops (integers in decimal):
//   seed S                  seed_u64(S)                       -> no output
//   seedw N w0 .. wN-1      seed_from_python_int_words        -> no output
//   setstate I m0 .. m623   setstate                          -> no output
//   getstate                -> "S I m0 .. m623"
//   g32                     -> genrand32()
//   rnd                     -> random() as 16 hex digits of the IEEE-754 bits
//   bits K                  -> getrandbits(K)
//   below N                 -> randbelow(N)
//   rr STOP                 -> randrange(STOP)
//   rr2 START STOP          -> randrange(START, STOP)
//   ri A B                  -> randint(A, B)
//   shuf N                  -> shuffle(list(range(N)))   (list format below)
//   choice N                -> choice(list(range(N)))
//   sample N K              -> sample(list(range(N)), K) (list format below)
//   setsize K               -> PyRandom::sample_setsize(K)
// Lists of length <= 64 print as "L v0 v1 ...", longer ones as
// "H len hash" with hash = fold(h = h*1000003 + v + 1 mod 2**64) from h = 0.
// An op that throws prints "ERR".
#include "../pyrandom.hpp"

#include <cinttypes>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

static void print_list(const std::vector<uint64_t>& v) {
    if (v.size() <= 64) {
        std::fputs("L", stdout);
        for (uint64_t x : v) std::printf(" %" PRIu64, x);
        std::fputs("\n", stdout);
    } else {
        uint64_t h = 0;
        for (uint64_t x : v) h = h * 1000003ULL + x + 1;
        std::printf("H %zu %" PRIu64 "\n", v.size(), h);
    }
}

static std::vector<uint64_t> iota_vec(uint64_t n) {
    std::vector<uint64_t> v(n);
    for (uint64_t i = 0; i < n; ++i) v[i] = i;
    return v;
}

int main() {
    std::ios::sync_with_stdio(false);
    xf::PyRandom rng;
    std::string op;
    while (std::cin >> op) {
        try {
            if (op == "seed") {
                uint64_t s; std::cin >> s;
                rng.seed_u64(s);
            } else if (op == "seedw") {
                size_t n; std::cin >> n;
                std::vector<uint32_t> w(n);
                for (auto& x : w) std::cin >> x;
                rng.seed_from_python_int_words(w.data(), n);
            } else if (op == "setstate") {
                int idx; std::cin >> idx;
                uint32_t mt[624];
                for (auto& x : mt) std::cin >> x;
                rng.setstate(mt, idx);
            } else if (op == "getstate") {
                uint32_t mt[624]; int idx;
                rng.getstate(mt, idx);
                std::printf("S %d", idx);
                for (uint32_t x : mt) std::printf(" %" PRIu32, x);
                std::fputs("\n", stdout);
            } else if (op == "g32") {
                std::printf("%" PRIu32 "\n", rng.genrand32());
            } else if (op == "rnd") {
                double d = rng.random();
                uint64_t b; std::memcpy(&b, &d, sizeof b);
                std::printf("%016" PRIx64 "\n", b);
            } else if (op == "bits") {
                int k; std::cin >> k;
                std::printf("%" PRIu64 "\n", rng.getrandbits(k));
            } else if (op == "below") {
                uint64_t n; std::cin >> n;
                std::printf("%" PRIu64 "\n", rng.randbelow(n));
            } else if (op == "rr") {
                int64_t s; std::cin >> s;
                std::printf("%" PRId64 "\n", rng.randrange(s));
            } else if (op == "rr2") {
                int64_t a, b; std::cin >> a >> b;
                std::printf("%" PRId64 "\n", rng.randrange(a, b));
            } else if (op == "ri") {
                int64_t a, b; std::cin >> a >> b;
                std::printf("%" PRId64 "\n", rng.randint(a, b));
            } else if (op == "shuf") {
                uint64_t n; std::cin >> n;
                auto v = iota_vec(n);
                rng.shuffle(v);
                print_list(v);
            } else if (op == "choice") {
                uint64_t n; std::cin >> n;
                auto v = iota_vec(n);
                std::printf("%" PRIu64 "\n", rng.choice(v));
            } else if (op == "sample") {
                uint64_t n, k; std::cin >> n >> k;
                auto v = iota_vec(n);
                print_list(rng.sample(v, static_cast<size_t>(k)));
            } else if (op == "setsize") {
                uint64_t k; std::cin >> k;
                std::printf("%" PRIu64 "\n", xf::PyRandom::sample_setsize(k));
            } else {
                std::fprintf(stderr, "unknown op %s\n", op.c_str());
                return 2;
            }
        } catch (const std::exception&) {
            std::puts("ERR");
        }
    }
    return 0;
}
