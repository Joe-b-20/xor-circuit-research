"""Separate the one-side numerical cut conditions from the joint bound.

The synthetic example is a correct, fresh, deliberately inefficient AES
circuit. It passes all 910 instances of the scalar inequalities in
Core.cutInequalities wherever their leakage hypothesis holds. This does
not say it is minimal or that it passes every other necessary condition.
"""
from collections import Counter
import json

import blockers
import sharing

from sharing import BLOCKS, cone, select
from span import Circuit, witness
from twoview import FULL, scan, splits


def sample():
    # Keep the first 19 witness gates so that stage values 39 and 50
    # exist. Add a 2 x 2 grid of stripe 0 / stripe 3 roots with two
    # children using stripe 7. An extra five-gate tree on stripes 1,2,7
    # makes projecting onto each block's minimum window too expensive.
    base = witness()
    c = Circuit(base)
    gates = base[:19] + [
        (16, 11), (16, 19), (24, 11), (24, 19), (51, 23), (54, 7),
        (9, 50), (57, 39), (57, 15), (57, 23), (57, 31)]
    signals = {0: [52, 56, 55, 53], 3: [53, 56, 55, 52],
               1: [58, 60, 61, 59], 4: [60, 61, 58, 59]}
    row_mask = {sharing.ROWS[8 * i + pos]: z for pos, order in signals.items()
                for i, z in enumerate(order)}
    mapping = list(range(51))
    for wire, (a, b) in enumerate(base[19:], 51):
        u, v = mapping[a], mapping[b]
        if c.wires[wire] in row_mask:
            # Replace u XOR v with (u XOR z) XOR (v XOR z).
            z = row_mask[c.wires[wire]]
            gates.extend([(u, z), (v, z)])
            u, v = 30 + len(gates), 31 + len(gates)
        gates.append((u, v))
        mapping.append(31 + len(gates))
    return gates


def main():
    schedule = sample()
    assert len(schedule) == 131
    c = Circuit(schedule)
    cones = {r: cone(c, r) for r in BLOCKS}
    assert cones[0] & cones[3] == set(c.wires[51:62])
    full, tests = scan(schedule, list(splits()))
    counts = Counter()
    one_side = Counter()
    for (code, i, j), q in tests.items():
        if j != FULL:
            continue
        # In the second view, retain every nonstage shared result and its
        # original two operands. D,V,S,R,A specialize to E,K,m,r,A.
        m, r, e, a, k = (q[field] for field in ('S', 'R', 'D', 'A', 'V'))
        one_side[q['rebuilt']] += 1
        assert e <= k and q['rebuilt'] >= len(schedule)
        if not q['spill']:
            continue
        left = set().union(*(cones[t] for t in select(code)))
        right = set().union(*(cones[t] for t in select(63 ^ code)))
        b = len(left & right)
        d = m - r
        assert d >= 2 and e <= d and e < a and 2*a <= d*(d+1)
        assert r + e + 1 <= b and (m != 3 or e <= 1)
        assert e != d or a > k
        counts[(m, r, e, a, k, b)] += 1
    assert one_side == {131: 774, 133: 68, 134: 21, 135: 13, 136: 21, 137: 13}
    assert sum(counts.values()) == 136
    assert full['rank_shortening'] == full['shorter'] == 108
    assert full['strict_rejections'] == full['rank_shortening_without_single_replay_gain'] == 108
    assert full['rebuilt_sizes'][129] == 108
    example = tests[1, 247, 254]
    assert example == dict(D=4, V=2, S=6, R=3, A=2, spill=True, rebuilt=129)
    # Also compare with earlier source-span and simultaneous-block tests.
    # None of these specific tests detects a shortening here.
    assert tests[1, 247, FULL]['rebuilt'] == tests[1, FULL, 254]['rebuilt'] == 133
    assert tests[1, 131, 254]['rebuilt'] == 132
    old_span = blockers.scan(schedule)
    assert old_span['counts'] == dict(source_tests=1808, internal_tests=3184,
                                      displacement_tests=308432)
    old_projection = {key: len(v['violations']) for key, v in sharing.scan(c)['modes'].items()}
    assert old_projection == dict(per_block=0, common=0, identity=0)
    print(json.dumps(dict(selection_bit_order=BLOCKS, old_span=old_span,
                          old_projection_flags=old_projection, one_side_cases=sum(one_side.values()),
                          one_side_sizes=one_side, one_side_spills=[
                              dict(m=m, r=r, E=e, A=a, K=k, b=b, cases=n)
                              for (m, r, e, a, k, b), n in sorted(counts.items())],
                          all_ordered_pairs=full, block_0_example=dict(
                              left_stripes=[0, 1, 2, 4, 5, 6, 7], right_stripes=[1, 2, 3, 4, 5, 6, 7],
                              left_only=tests[1, 247, FULL],
                              right_only=tests[1, FULL, 254], joint=example)), indent=2))


if __name__ == '__main__':
    main()
