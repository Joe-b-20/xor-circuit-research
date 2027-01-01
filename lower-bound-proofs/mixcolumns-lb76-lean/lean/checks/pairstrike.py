"""A direction with three internal pairs and only one direct reader."""
from collections import Counter
from itertools import combinations
import json

from blockers import scan, reduce_by, span_basis
from sharing import BLOCKS, ROWS, TARGETS, select, cone, outside, replay
from span import Circuit, INPUTS, witness
from twoview import scan as scan_pair, splits


def example():
    base = witness()
    assert Circuit(base).wires[94] == ROWS[26]
    assert base[62] == (74, 35)
    sch = base[:62] + [(74, 52), (35, 52), (94, 95)]
    sch.extend((a + 2 * (a >= 94), b + 2 * (b >= 94)) for a, b in base[63:])
    return sch


def reader_check(c, cones):
    counts = Counter()
    for code in range(64):
        chosen = select(code)
        targets = set().union(*(TARGETS[r] for r in chosen))
        free = INPUTS | {0} | outside(c, cones, chosen).keys()
        read = Counter(x for v, p in c.parents.items() if v not in free for x in p if x in free)
        for x, t in read.items():
            blocked = {v for v in read if x ^ v not in free}
            for m in range(t):
                for cut in combinations(blocked, m):
                    counts[m] += 1
                    basis = span_basis(targets | (blocked - set(cut)))
                    assert not reduce_by(basis, x)
    return dict(sorted(counts.items()))


def main():
    sch = example()
    c = Circuit(sch)
    old = scan(sch)
    joint, _ = scan_pair(sch, list(splits()))
    assert not old["first"] and joint["rebuilt_sizes"] == {90: 2504}
    cones = {r: cone(c, r) for r in BLOCKS}
    counts = reader_check(c, cones)
    out = outside(c, cones, [2])
    local = {v: p for v,p in c.parents.items() if v not in out}
    free = INPUTS | {0} | out.keys()
    ports = {y for pair in local.values() for y in pair if y in free}
    x, deleted = c.wires[35], {c.wires[36], c.wires[50]}
    targets = TARGETS[2]
    readers = [c.wires.index(v) for v,p in local.items() if x in p]
    assert readers == [95] and x in ports
    pairs = [(95, 52), (96, 74), (113, 94)]
    assert len({i for p in pairs for i in p}) == 2 * len(pairs)
    for a,b in pairs:
        assert c.wires[a] in local and c.wires[b] in local
        assert c.wires[a] ^ c.wires[b] == x
    blockers = {y for y in ports if y ^ x not in free}
    assert deleted <= blockers and len(deleted) < len(pairs)
    before = span_basis(targets | blockers)
    after = span_basis(targets | (blockers - deleted))
    pivot = reduce_by(after, x).bit_length() - 1
    assert not reduce_by(before, x) and pivot >= 0

    def f(y):
        return y ^ (x if (reduce_by(after, y) >> pivot) & 1 else 0)

    assert not f(x) and all(f(y) == y for y in targets)
    assert {y for y in ports if f(y) not in free} == deleted
    buy = {y ^ x: (y, x) for y in deleted}
    known = free | buy.keys()
    keep = {}
    for v, (a,b) in local.items():
        assert f(v) == f(a) ^ f(b) and f(a) in known and f(b) in known
        if f(v) not in known:
            keep[f(v)] = f(a), f(b)
            known.add(f(v))
    size = replay(out, {**buy, **keep})
    assert size <= len(sch) + len(buy) - len(pairs)
    print(json.dumps(dict(gates=len(sch), old=old, joint=joint,
                         reader_tests_by_deletion_size=counts, selected=[2], source=35,
                         reader_results=readers, translated_pairs=pairs,
                         potential_blockers=sorted(c.wires.index(y) for y in blockers),
                         deleted=[36,50], rank_before=len(before), rank_after=len(after),
                         purchases=len(buy), rebuilt=size), indent=2))


if __name__ == "__main__":
    main()
