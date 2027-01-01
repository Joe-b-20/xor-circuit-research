"""Regression for Strike.readerDeletion and its rebuilding argument."""
import json

from blockers import scan, reduce_by, span_basis
from sharing import BLOCKS, ROWS, TARGETS, cone, outside, replay
from span import Circuit, INPUTS, witness
from twoview import scan as scan_pair, splits


def example():
    # Mask both inputs of the XOR producing output 10 by input 2.
    base = witness()
    assert Circuit(base).wires[76] == ROWS[10]
    assert base[44] == (52, 53)
    sch = base[:44] + [(52, 2), (53, 2), (76, 77)]
    sch.extend((a + 2 * (a >= 76), b + 2 * (b >= 76)) for a, b in base[45:])
    return sch


def main():
    sch = example()
    c = Circuit(sch)
    old = scan(sch)
    joint, _ = scan_pair(sch, list(splits()))
    assert not old["first"] and joint["rebuilt_sizes"] == {90: 2504}
    cones = {r: cone(c, r) for r in BLOCKS}
    out = outside(c, cones, [2])
    local = {v: p for v,p in c.parents.items() if v not in out}
    free = INPUTS | {0} | out.keys()
    ports = {y for pair in local.values() for y in pair if y in free}
    x, deleted = c.wires[2], c.wires[33]
    targets = TARGETS[2]
    readers = [c.wires.index(v) for v,p in local.items() if x in p]
    assert readers == [76, 77] and x in ports
    blockers = {y for y in ports if y ^ x not in free}
    assert deleted in blockers
    before = span_basis(targets | blockers)
    after = span_basis(targets | (blockers - {deleted}))
    pivot = reduce_by(after, x).bit_length() - 1
    assert not reduce_by(before, x) and pivot >= 0

    def f(y):
        return y ^ (x if (reduce_by(after, y) >> pivot) & 1 else 0)

    assert not f(x) and all(f(y) == y for y in targets)
    assert {y for y in ports if f(y) not in free} == {deleted}
    buy = {deleted ^ x: (deleted, x)}
    known = free | buy.keys()
    keep = {}
    for v, (a,b) in local.items():
        assert f(v) == f(a) ^ f(b) and f(a) in known and f(b) in known
        if f(v) not in known:
            keep[f(v)] = f(a), f(b)
            known.add(f(v))
    size = replay(out, {**buy, **keep})
    assert size <= len(sch) + len(buy) - len(readers)
    print(json.dumps(dict(gates=len(sch), old=old, joint=joint,
                         selected=[2], source=2, reader_results=readers,
                         potential_blockers=sorted(c.wires.index(y) for y in blockers),
                         deleted=33, rank_before=len(before), rank_after=len(after),
                         purchases=len(buy), rebuilt=size), indent=2))


if __name__ == "__main__":
    main()
