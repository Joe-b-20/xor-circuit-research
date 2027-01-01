"""Independent arithmetic and witness checks. Run with Python 3.10 or newer."""
from itertools import combinations, product
from pathlib import Path
import json
import re

PROJ = Path(__file__).resolve().parents[1]
MASK = 0x89898989
INPUTS = [1 << j for j in range(32)]
LOW = [x for x in INPUTS if x & MASK]


def mix(x):
    """AES byte recurrence using the XOR of all bytes and cyclic differences."""
    a = x.to_bytes(4, "little")
    total = a[0] ^ a[1] ^ a[2] ^ a[3]
    out = 0
    for i in range(4):
        y = a[i] ^ a[(i + 1) % 4]
        twice = ((y << 1) & 255) ^ (0x1B if y & 128 else 0)
        out |= (total ^ a[i] ^ twice) << (8 * i)
    return out


ROWS = [sum(x for x in INPUTS if mix(x) & bit) for bit in INPUTS]
GOALS = [x & MASK for x in ROWS if x & MASK]
assert len(set(GOALS)) == len(GOALS) == 20
assert not set(GOALS).intersection(LOW)


def load_pairs(filename, name):
    text = (PROJ / filename).read_text().split("def " + name + " ", 1)[1]
    block = text.split(":= [", 1)[1].split("]", 1)[0]
    pairs = re.findall(r"\((0x[\da-f]+|\d+),\s*(0x[\da-f]+|\d+)\)", block)
    assert len(pairs) == block.count("(") == block.count(")")
    return [(int(a, 0), int(b, 0)) for a, b in pairs]


def indexed():
    wires = INPUTS.copy()
    for i, j in load_pairs("Witness.lean", "schedule"):
        a, b = wires[i], wires[j]
        yield a, b
        wires.append(a ^ b)


def verify(gates, short=False):
    depth = {x: 0 for x in LOW if short} if short else dict.fromkeys(INPUTS, 0)
    keys = set(LOW)
    charged = visible = 0
    for x, y in gates:
        v = x ^ y
        assert x in depth and y in depth
        depth[v] = 1 + max(depth[x], depth[y])
        if v & MASK:
            visible += 1
            keys.add(v & MASK)
            charged += bool(x & MASK and y & MASK)
    assert all(t in depth for t in (GOALS if short else ROWS))
    return dict(gates=len(gates), depth=max(depth.values()), visible=visible,
                charged=charged, new=len(keys) - len(LOW),
                entries=visible - charged, repeats=charged + len(LOW) - len(keys))


def exhaustive(gates):
    """Boolean replay on every assignment of the twelve inputs."""
    for w in range(4096):
        bits = {x: (w >> j) & 1 for j, x in enumerate(LOW)}
        x = sum(k for k in bits if bits[k])
        for a, b in gates:
            bits[a ^ b] = bits[a] ^ bits[b]
        assert sum(bits.get(y & MASK, 0) << i for i, y in enumerate(ROWS)) == mix(x)


def triangles():
    # Enumerate all admissible pure helper pairs without assuming a fixed height.
    anchors = {1, 2, 4, 8, 51, 102, 204, 153, 62, 109, 203, 151}
    helpers = sorted(x for x in range(256) if x & 15 and x not in anchors)
    assert all(x ^ y not in anchors for x, y in combinations(anchors, 2))
    inc = {x: sum((a ^ b) == x for a, b in combinations(anchors, 2)) for x in helpers}
    for x in helpers:
        assert inc[x] <= 1 + int((x & 15) in (5, 10, 15))
    cnt = best = 0
    for x, y in combinations(helpers, 2):
        count = inc[x] + inc[y] + int((x ^ y) in anchors)
        best = max(best, count)
        cnt += 1
    assert best == 4
    return dict(helpers=len(helpers), unordered_pairs=cnt, max_triangles=best)


def finite_check():
    # Express the two contact bounds with binomial coefficients.
    def choose(n):
        return n * (n - 1) // 2

    def need(p, a, b, u):
        if a < min(6 - p, 4):
            return False
        return p > 2 or a + min(choose(u - b + 1), choose(a)) >= [12, 11, 8][p]

    total = enough = 0
    for p, q in product(range(5), repeat=2):
        for u in range(14 - p - q):
            mixed_repeats = 13 - p - q - u
            capacity = (mixed_repeats + 1) ** 2 // 4
            capacity += sum(x for x in [p, q] if x <= 2)
            for a, b in product(range(u + 1), repeat=2):
                total += 1
                if capacity >= 8:
                    enough += 1
                    assert not (need(p, a, b, u) and need(q, b, a, u))
    return dict(profiles=total, with_offset_capacity=enough, survivors=0)


def main():
    short = load_pairs("TwelveInput.lean", "program34")[::-1]
    lift = load_pairs("Lift34.lean", "lift34")[::-1]
    restricted = verify(short, True)
    full = verify(lift)
    baseline = verify(list(indexed()))
    assert (baseline["gates"], baseline["depth"]) == (88, 5)
    assert restricted["gates"] == 34
    assert (full["gates"], full["new"], full["visible"], full["repeats"]) == (103, 34, 48, 0)
    assert short == [(x & MASK, y & MASK) for x, y in lift
                     if x & MASK and y & MASK and (x ^ y) & MASK]
    exhaustive(short)
    print(json.dumps(dict(restricted=restricted, lifted=full, witness88=baseline,
                          assignments_checked=4096, pure=triangles(),
                          capacities=finite_check()), indent=2, sort_keys=True))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this check")
    main()
