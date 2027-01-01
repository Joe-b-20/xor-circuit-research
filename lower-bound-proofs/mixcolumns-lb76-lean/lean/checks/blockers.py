"""Check the stronger obstruction span bound, rebuilding each counterexample.
Run python3 checks/blockers.py within the unpacked proof project.
"""
import json
from collections import Counter
from bridges import single_bridge, rank
from sharing import BLOCKS, TARGETS, cone, outside, padded, replay, select
from span import Circuit, INPUTS, injected, witness


def span_basis(vectors):
    basis = {}
    for x in vectors:
        while x:
            b = x.bit_length() - 1
            if b not in basis:
                basis[b] = x
                break
            x ^= basis[b]
    return basis


def reduce_by(basis, x):
    for bit in sorted(basis, reverse=True):
        if (x >> bit) & 1:
            x ^= basis[bit]
    return x


def rebuild(out, remnant, free, targets, sources, basis, direction):
    # A coordinate on which the reduced direction is 1 defines a functional.
    pivot = reduce_by(basis, direction).bit_length() - 1
    assert pivot >= 0

    def transform(x):
        return x ^ direction if (reduce_by(basis, x) >> pivot) & 1 else x

    assert all(transform(a) in free for a in sources)
    assert all(transform(a) == a for a in targets)
    active = {}
    for g, (x, y) in remnant.items():
        a, b, z = transform(x), transform(y), transform(g)
        assert a ^ b == z
        if z not in free and z not in active:
            assert a and b
            active[z] = a, b
    n = replay(out, active)
    assert n < len(out) + len(remnant)
    return n


def scan(schedule):
    c = Circuit(schedule)
    ids = {x: i for i, x in enumerate(c.wires)}
    cones = {r: cone(c, r) for r in BLOCKS}
    counts = Counter()
    first = {}
    for code in range(64):
        chosen = select(code)
        targets = set().union(*(TARGETS[r] for r in chosen))
        out = outside(c, cones, chosen)
        remnant = {x: p for x, p in c.parents.items() if x not in out}
        free = INPUTS | {0} | out.keys()
        reads = {x for pair in remnant.values() for x in pair}
        sources = reads & free
        seen = {}
        for u in sorted(reads | remnant.keys()):
            options = [0] if u in free else sorted(free)
            for y in options:
                d = u ^ y
                if d not in seen:
                    blocked = {z for z in sources if (z ^ d) not in free}
                    seen[d] = span_basis(blocked | targets)
                basis = dict(seen[d])
                v = y
                while v:
                    b = v.bit_length() - 1
                    if b not in basis:
                        basis[b] = v
                        break
                    v ^= basis[b]
                kind = 'source' if u in free else 'displacement' if y else 'internal'
                counts[kind + '_tests'] += 1
                if reduce_by(basis, d):
                    n = rebuild(out, remnant, free, targets, sources, basis, d)
                    counts[kind + '_flags'] += 1
                    if kind == 'source':
                        if rank((sources - {u}) | targets) == rank(sources | targets):
                            counts['extra_source_flags'] += 1
                    if kind not in first:
                        first[kind] = [chosen,ids[u],ids.get(y),n]
    return dict(gates=len(schedule), counts=dict(counts), first=first)


if __name__ == "__main__":
    original = witness()
    altered = injected(original)
    results = [scan(s) for s in (original, altered, padded(altered), single_bridge(original))]
    print(json.dumps(results, indent=2))
