"""Independent finite checks for the route-98 checkpoint. No Lean premises."""
from itertools import combinations
import json

from recheck import INPUTS, ROWS, indexed


def stripe(i):
    return 0x01010101 << i


def stage_and_cost():
    gates = list(indexed())
    stage = set(INPUTS)
    seen = stage.copy()
    for a, b in gates:
        z = a ^ b
        assert a in seen and b in seen and z not in seen
        if a in stage and b in stage and any(z & stripe(i) == z for i in range(8)):
            stage.add(z)
        seen.add(z)
    assert set(ROWS) <= seen
    boxes = [stage.copy() for _ in range(8)]
    for i in (1, 4):
        for a, b in gates:
            if not (a ^ b) & stripe(i) and a in boxes[i] and b in boxes[i]:
                boxes[i].add(a ^ b)
    ancestor = [set(ROWS[i::8]) for i in range(8)]
    for group in ancestor:
        for a, b in reversed(gates):
            if a ^ b in group:
                group.update((a, b))
    for i in (0, 3):
        ancestor[i] |= ancestor[i+1] & boxes[i+1]
    routes = [ancestor[i] - boxes[i] for i in range(8)]
    private = [len(s) for s in routes]
    assert len(stage - set(INPUTS)) + sum(private) == 88
    assert len(set.union(stage, *routes)) == len(seen)
    affected = set()
    lens = []
    for i, group in enumerate(routes):
        window = stripe(i) | stripe((i-1) % 8)
        if i in (1, 3, 4):
            window |= stripe(7)
        if i == 4:
            window |= stripe(2)
        if any(x & ~window for x in group):
            affected.add(i-1 if i in (1, 4) else i)
        live = sum(1 for a, b in gates if a ^ b in group and a & window and b & window
                   and (a ^ b) & window and (a ^ b) & window not in stage)
        lens.append(live)
    assert lens == private
    return dict(stage_gates=len(stage)-32, stage_masks=sorted(hex(x) for x in stage-set(INPUTS)),
                private_gates=private, projected_gates=lens, affected=sorted(affected),
                physical=len(gates), routed=sum(private)+len(stage)-32)


def patterns():
    blocks = [0, 2, 3, 5, 6, 7]
    broad, edge = [], []
    for k in range(7):
        for subset in combinations(blocks, k):
            s = set(subset)
            if len(s & {0, 3, 7}) < 2 or len(s & {2, 5, 6}) < 2:
                continue
            broad.append(subset)
            for j in range(k+1):
                for branch in combinations(subset, j):
                    b = set(branch)
                    if not (2 in b or {5, 6} <= b or {2, 5, 6} <= s):
                        continue
                    assert 89 + 2*k + j >= 98
                    if 89 + 2*k + j == 98:
                        assert branch == (2,)
                        edge.append(subset)
    assert len(broad) == 16 and len(edge) == 6
    return dict(at_physical_76=broad, also_routed_98=edge)


def local_circuits():
    steps = [(1, 4), (16, 32), (5, 48), (8, 53), (1, 128), (2, 32),
             (34, 64), (98, 129), (53, 227), (61, 129), (4, 61), (57, 64)]
    for j in (2, 5, 6):
        def expand(x):
            return sum(1 << (j-1 + 8*(i % 4) + i//4) for i in range(8) if x >> i & 1)
        for free in (False, True):
            available = set(INPUTS)
            if free:
                available.add(expand(53))
            for a, b in steps[3 if free else 0:]:
                assert expand(a) in available and expand(b) in available
                available.add(expand(a ^ b))
            assert set(ROWS[j::8]) <= available
    return dict(stripes=[2, 5, 6], without_extra=12, with_extra=9)


def three_helpers():
    # In the 4,5,6 coordinates, a single helper can be combined with
    # any single-stripe value or even any of the eight target rows.
    def shrink(x):
        return sum(((x >> (i + j*8)) & 1) << (4*(i-4) + j)
                   for i in (4, 5, 6) for j in range(4))
    rows = {shrink(x) for i in (5, 6) for x in ROWS[i::8]}
    assert len(rows) == 8 and all(not any((x ^ y) == z for z in rows)
                                  for x in rows for y in rows)
    easy = rows | {x << i for i in (0, 4, 8) for x in range(16)}
    hits = {x: {r for r in rows if x ^ r in easy} for x in range(1, 4096)}
    assert max(map(len, hits.values())) == 2
    doubles = [x for x, h in hits.items() if len(h) == 2]
    assert all(len(hits.get(x ^ r, ())) < 2 for x in doubles for r in rows)
    # Three pair edges would give three target labels with XOR zero.
    # Seven rows need two doubles and both edges to a common third helper.
    tested = 0
    for a, b in combinations(doubles, 2):
        for r in rows:
            c = a ^ r
            if c and b ^ c in rows:
                tested += 1
                assert len(hits[a] | hits[b] | hits[c] | {r, b ^ c}) <= 6
    return dict(doubles=len(doubles), common_neighbor_tests=tested, maximum_bound=6)


if __name__ == '__main__':
    print(json.dumps(dict(witness=stage_and_cost(), patterns=patterns(),
                          local=local_circuits(), three=three_helpers()), indent=2, sort_keys=True))
