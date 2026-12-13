"""Bit-exactness tests: xf::PyRandom (pyrandom.hpp) vs CPython random.Random.

Compiles tests/test_pyrandom.cpp with g++ into a temp dir, generates
operation scripts, runs them both through CPython's random.Random and the
native driver, and compares every output line (including full getstate()
dumps).

    python3 tests/test_pyrandom.py            # run as a script (unittest main)
    python3 -m unittest tests/test_pyrandom.py
    PYRANDOM_SANITIZE=1 python3 tests/test_pyrandom.py   # ASan+UBSan build

Environment: CXX (default g++), PYRANDOM_SANITIZE=1 to build with
-fsanitize=address,undefined.
"""

import os
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from math import ceil, log

HERE = os.path.dirname(os.path.abspath(__file__))
DRIVER_SRC = os.path.join(HERE, "test_pyrandom.cpp")
U64 = (1 << 64) - 1
M64 = 1 << 64

_driver = None
_tmpdir = None


def build_driver():
    global _driver, _tmpdir
    if _driver is not None:
        return _driver
    _tmpdir = tempfile.mkdtemp(prefix="pyrandom_test_")
    exe = os.path.join(_tmpdir, "test_pyrandom")
    cxx = os.environ.get("CXX", "g++")
    cmd = [cxx, "-std=c++17", "-O2", "-Wall", "-Wextra", "-Werror", "-o", exe, DRIVER_SRC]
    if os.environ.get("PYRANDOM_SANITIZE") == "1":
        cmd[4:4] = ["-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    subprocess.run(cmd, check=True)
    _driver = exe
    return exe


def run_native(ops):
    script = "\n".join(" ".join(str(t) for t in op) for op in ops) + "\n"
    p = subprocess.run([build_driver()], input=script, capture_output=True, text=True)
    if p.returncode != 0:
        raise AssertionError(f"driver failed rc={p.returncode}: {p.stderr[-2000:]}")
    return p.stdout.splitlines()


def fmt_list(v):
    if len(v) <= 64:
        return "L" + "".join(" %d" % x for x in v)
    h = 0
    for x in v:
        h = (h * 1000003 + x + 1) & U64
    return "H %d %d" % (len(v), h)


def fmt_state(rng):
    st = rng.getstate()[1]
    return "S %d " % st[624] + " ".join(str(x) for x in st[:624])


def py_setsize(k):
    s = 21
    if k > 5:
        s += 4 ** ceil(log(k * 3, 4))
    return min(s, U64)


def int_words(x):
    x = abs(x)
    w = []
    while x:
        w.append(x & 0xFFFFFFFF)
        x >>= 32
    return w


def run_python(ops, rng=None):
    """Execute ops on a CPython random.Random; return expected output lines."""
    rng = rng if rng is not None else random.Random()
    out = []
    for op in ops:
        name, args = op[0], op[1:]
        try:
            if name == "seed":
                rng.seed(args[0])
            elif name == "seedw":
                n = args[0]
                rng.seed(sum(w << (32 * i) for i, w in enumerate(args[1:1 + n])))
            elif name == "setstate":
                rng.setstate((3, tuple(args[1:625]) + (args[0],), None))
            elif name == "getstate":
                out.append(fmt_state(rng))
            elif name == "g32":
                out.append(str(rng.getrandbits(32)))
            elif name == "rnd":
                out.append("%016x" % struct.unpack("<Q", struct.pack("<d", rng.random()))[0])
            elif name == "bits":
                out.append(str(rng.getrandbits(args[0])))
            elif name == "below":
                out.append(str(rng._randbelow(args[0])))
            elif name == "rr":
                out.append(str(rng.randrange(args[0])))
            elif name == "rr2":
                out.append(str(rng.randrange(args[0], args[1])))
            elif name == "ri":
                out.append(str(rng.randint(args[0], args[1])))
            elif name == "shuf":
                v = list(range(args[0]))
                rng.shuffle(v)
                out.append(fmt_list(v))
            elif name == "choice":
                out.append(str(rng.choice(list(range(args[0])))))
            elif name == "sample":
                out.append(fmt_list(rng.sample(list(range(args[0])), args[1])))
            elif name == "setsize":
                out.append(str(py_setsize(args[0])))
            else:
                raise ValueError("unknown op " + name)
        except (ValueError, IndexError):
            out.append("ERR")
    return out


# ------------------------------------------------------------------ generators

I64_MIN, I64_MAX = -(1 << 63), (1 << 63) - 1


def rand_u64_interesting(g):
    c = g.randrange(6)
    if c == 0:
        return g.getrandbits(g.randint(1, 64)) or 1
    if c == 1:
        p = g.randint(0, 63)
        return max(1, (1 << p) + g.randint(-2, 2))
    if c == 2:
        return g.randint(1, 50)
    if c == 3:
        return max(1, U64 - g.randrange(4))
    if c == 4:
        return g.getrandbits(63) or 1
    return g.randint(1, 1 << 20)


def rand_mixed_op(g):
    c = g.randrange(14)
    if c == 0:
        return ("g32",)
    if c == 1:
        return ("rnd",)
    if c == 2:
        return ("bits", g.randint(1, 64))
    if c == 3:
        return ("below", rand_u64_interesting(g))
    if c == 4:
        return ("rr", g.choice([g.randint(-3, 3), g.randint(1, 1000), g.getrandbits(63)]))
    if c == 5:
        a = g.choice([g.randint(-1000, 1000), -g.getrandbits(62), I64_MIN])
        b = a + g.choice([g.randint(-2, 2), g.randint(1, 1000), g.getrandbits(62)])
        b = max(I64_MIN, min(I64_MAX, b))
        return ("rr2", a, b)
    if c == 6:
        a = g.choice([g.randint(-1000, 1000), -g.getrandbits(62), I64_MIN + 1])
        b = a + g.choice([g.randint(-2, 2), g.randint(0, 1000), g.getrandbits(62)])
        b = max(I64_MIN, min(I64_MAX, b))
        return ("ri", a, b)
    if c == 7:
        return ("shuf", g.choice([g.randint(0, 10), g.randint(0, 300)]))
    if c == 8:
        return ("choice", g.choice([g.randint(0, 5), g.randint(1, 5000)]))
    if c in (9, 10):
        n = g.choice([g.randint(0, 30), g.randint(0, 400), g.randint(0, 3000)])
        k = g.choice([g.randint(0, n), min(n, g.randint(0, 25)), n, n + 1])
        return ("sample", n, k)
    if c == 11:
        return ("getstate",)
    if c == 12:
        return ("bits", g.choice([32, 33, 63, 64]))
    return ("below", g.choice([1, 2, 3, (1 << 63) - 1, 1 << 63, (1 << 63) + 1, U64]))


EDGE_SEEDS = [0, 1, 2, 3, 0xFFFFFFFF, 1 << 32, (1 << 32) + 1, (1 << 63) - 1, 1 << 63, U64,
              12345, 0xDEADBEEF, 0x123456789ABCDEF0]


class Counter:
    ops = 0
    lines = 0


def check(tc, ops, label=""):
    exp = run_python(ops)
    got = run_native(ops)
    Counter.ops += len(ops)
    Counter.lines += len(exp)
    tc.assertEqual(len(exp), len(got), f"{label}: line count differs")
    for i, (e, n) in enumerate(zip(exp, got)):
        if e != n:
            tc.fail(f"{label}: first mismatch at output line {i}:\n  python: {e[:300]}\n  native: {n[:300]}")


class TestPyRandom(unittest.TestCase):

    def test_seeds_many(self):
        """2,000+ seeds (edges + 63-bit + all widths): initial state, mixed ops, final state."""
        g = random.Random(1001)
        seeds = list(EDGE_SEEDS)
        seeds += [g.getrandbits(63) for _ in range(1200)]
        seeds += [g.getrandbits(g.randint(1, 64)) for _ in range(800)]
        seeds += [(1 << p) + d for p in range(64) for d in (-1, 0, 1) if 0 <= (1 << p) + d <= U64]
        ops = []
        for s in seeds:
            ops.append(("seed", s))
            ops.append(("getstate",))
            for _ in range(g.randint(5, 40)):
                ops.append(rand_mixed_op(g))
            ops.append(("getstate",))
        check(self, ops, "seeds_many")
        self.__class__.n_seeds = len(seeds)

    def test_long_mixed(self):
        """Long interleaved sequences crossing many 624-word regenerations."""
        g = random.Random(2002)
        for s in (0, U64, g.getrandbits(63), g.getrandbits(63)):
            ops = [("seed", s)]
            for _ in range(30000):
                ops.append(rand_mixed_op(g))
            ops.append(("getstate",))
            check(self, ops, f"long_mixed seed={s}")

    def test_wide_seed_words(self):
        """seed_from_python_int_words for ints wider than 64 bits (and abs())."""
        g = random.Random(3003)
        vals = [0, 1, 1 << 64, (1 << 64) + 1, (1 << 96) - 1, 1 << 200, 3 ** 300]
        vals += [g.getrandbits(g.randint(1, 4000)) for _ in range(200)]
        ops = []
        for v in vals:
            w = int_words(v)
            ops.append(("seedw", len(w)) + tuple(w))
            ops.append(("getstate",))
            ops.append(("rnd",))
            # high zero words must be ignored
            ops.append(("seedw", len(w) + 2) + tuple(w) + (0, 0))
            ops.append(("getstate",))
        check(self, ops, "wide_seed")
        # negative ints seed like abs(): python side check only
        self.assertEqual(random.Random(-12345).random(), random.Random(12345).random())

    def test_getrandbits_all_k(self):
        g = random.Random(4004)
        ops = [("seed", 777)]
        for _ in range(200):
            for k in range(1, 65):
                ops.append(("bits", k))
        for _ in range(5000):
            ops.append(("bits", g.randint(1, 64)))
        ops.append(("getstate",))
        check(self, ops, "getrandbits")
        # Out-of-API widths are rejected natively without consuming state.
        # (CPython 3.12 returns 0 for getrandbits(0); k > 64 is a big int.)
        self.assertEqual(run_native([("seed", 1), ("bits", 0), ("bits", 65), ("g32",)])[:2], ["ERR", "ERR"])
        self.assertEqual(run_native([("seed", 1), ("bits", 0), ("g32",)])[1],
                         str(random.Random(1).getrandbits(32)))

    def test_random_doubles(self):
        g = random.Random(5005)
        ops = []
        for _ in range(20):
            ops.append(("seed", g.getrandbits(63)))
            ops += [("rnd",)] * 5000
            ops.append(("getstate",))
        check(self, ops, "random_doubles")

    def test_randbelow(self):
        """n near every power of two up to 2**64-1, plus arbitrary n."""
        g = random.Random(6006)
        ops = [("seed", 99)]
        for p in range(0, 65):
            for d in range(-3, 4):
                n = (1 << p) + d
                if 1 <= n <= U64:
                    ops += [("below", n)] * 20
        for _ in range(20000):
            ops.append(("below", rand_u64_interesting(g)))
        ops += [("below", (1 << 63) + 1)] * 500  # worst-case rejection (~50%)
        ops.append(("getstate",))
        check(self, ops, "randbelow")

    def test_ranges(self):
        g = random.Random(7007)
        ops = [("seed", 4242)]
        for _ in range(20000):
            ops.append(rand_mixed_op(g) if g.random() < 0.2 else
                       g.choice([("rr", g.randint(-5, 10 ** 6)),
                                 ("rr2", g.randint(-10 ** 6, 10 ** 6), g.randint(-10 ** 6, 10 ** 6)),
                                 ("ri", g.randint(-10 ** 6, 10 ** 6), g.randint(-10 ** 6, 10 ** 6)),
                                 ("rr2", I64_MIN, I64_MAX), ("ri", I64_MIN, I64_MAX - 1),
                                 ("ri", I64_MIN + 1, I64_MAX), ("ri", 5, 5), ("rr2", 5, 5),
                                 ("rr", 0), ("rr", I64_MAX), ("ri", I64_MAX, I64_MAX)]))
        ops.append(("getstate",))
        check(self, ops, "ranges")

    def test_shuffle_lengths(self):
        ops = [("seed", 31337)]
        for n in range(0, 3001):
            ops.append(("shuf", n))
            if n % 97 == 0:
                ops.append(("getstate",))
        ops.append(("getstate",))
        check(self, ops, "shuffle")

    def test_choice(self):
        g = random.Random(8008)
        ops = [("seed", 5)]
        for n in list(range(0, 300)) + [g.randint(1, 10 ** 6) for _ in range(3000)]:
            ops.append(("choice", n))
        ops.append(("getstate",))
        check(self, ops, "choice")

    def test_sample_threshold(self):
        """n = 1..2000 with k sweeping 0..n, plus exact branch boundaries."""
        g = random.Random(9009)
        ops = [("seed", 2024)]
        nsamples = 0
        for n in range(0, 2001):
            ks = {0, n, n // 2, min(n, 5), min(n, 6), min(n, 21), min(n, 22), min(n, 85), min(n, 86)}
            ks.update(g.randint(0, n) for _ in range(4))
            if n <= 120:
                ks.update(range(0, n + 1))  # every k for small n
            for k in sorted(ks):
                ops.append(("sample", n, k))
                nsamples += 1
            ops.append(("sample", n, n + 1))  # ERR
            if n % 50 == 0:
                ops.append(("getstate",))
        # exact boundaries: n == setsize (pool) and n == setsize + 1 (set),
        # for every k up to 1400, and every k with 3k crossing a power of 4
        boundary = 0
        for k in list(range(0, 1400)) + [5461, 5462, 21845, 21846]:
            s = py_setsize(k)
            for n in (s - 1, s, s + 1):
                if n >= k:
                    ops.append(("sample", n, k))
                    boundary += 1
        ops.append(("getstate",))
        check(self, ops, "sample")
        self.__class__.sample_counts = (nsamples, boundary)

    def test_setsize_formula(self):
        g = random.Random(1010)
        ks = list(range(0, 200000))
        for m in range(1, 33):
            for d in range(-3, 4):
                v = (4 ** m) // 3 + d
                if v >= 0:
                    ks.append(v)
        ks += [g.getrandbits(g.randint(1, 63)) for _ in range(20000)]
        ks += [U64, U64 // 3, U64 // 3 + 1]
        check(self, [("setsize", k) for k in ks], "setsize")

    def test_state_transfer(self):
        """Python -> native setstate mid-stream, native -> Python getstate, both continue."""
        g = random.Random(1111)
        trials = 0
        for t in range(300):
            py = random.Random(g.getrandbits(63))
            # advance Python by a random amount so the index is arbitrary (incl. 0 / 624)
            adv = g.choice([0, 1, 623, 624, 625, g.randint(0, 3000)])
            for _ in range(adv):
                py.getrandbits(32)
            if t == 0:
                py.setstate((3, py.getstate()[1][:624] + (0,), None))
            st = py.getstate()[1]
            part_a = [rand_mixed_op(g) for _ in range(g.randint(1, 60))]
            part_b = [rand_mixed_op(g) for _ in range(g.randint(1, 60))]
            ops = [("setstate", st[624]) + tuple(st[:624])] + part_a + [("getstate",)] + part_b + [("getstate",)]
            got = run_native(ops)
            # Python continues the same live generator through A (stream must agree)
            exp_a = run_python(part_a + [("getstate",)], py)
            self.assertEqual(exp_a, got[:len(exp_a)], f"transfer {t}: part A")
            # Native state handed back to a fresh Python generator, continued in Python
            words = got[len(exp_a) - 1].split()
            idx, mt = int(words[1]), tuple(int(x) for x in words[2:])
            fresh = random.Random()
            fresh.setstate((3, mt + (idx,), None))
            exp_b = run_python(part_b + [("getstate",)], fresh)
            self.assertEqual(exp_b, got[len(exp_a):], f"transfer {t}: part B")
            trials += 1
            Counter.ops += len(ops)
        # invalid index rejected like Python
        bad = [("setstate", 625) + (0,) * 624, ("setstate", -1) + (0,) * 624]
        self.assertEqual(run_native(bad), ["ERR", "ERR"])
        self.__class__.transfer_trials = trials


def tearDownModule():
    if _tmpdir:
        shutil.rmtree(_tmpdir, ignore_errors=True)
    print(f"\n[pyrandom] ops executed: {Counter.ops}, output lines compared: {Counter.lines}",
          file=sys.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
