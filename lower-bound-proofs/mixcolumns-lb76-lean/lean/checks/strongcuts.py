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
from twoview import FULL, inject, scan, splits


def sample():
    # Bit 0 is used only by block 0, bit 3 only by block 3. Both use bit 7.
    # Each of the first four gates mixes a bit from stripe 0 with one from
    # stripe 3. Two of those roots get a second, stripe-7 operand.
    gates = [(16, 11), (16, 19), (24, 11), (24, 19), (32, 23), (35, 7)]
    masks = {8 * i: z for i, z in enumerate((33, 37, 36, 34))}
    masks.update({8 * i + 3: z for i, z in enumerate((34, 37, 36, 33))})
    return inject(witness(), gates, masks)


def main():
    schedule = sample()
    assert len(schedule) == 110
    c = Circuit(schedule)
    cones = {r: cone(c, r) for r in BLOCKS}
    assert cones[0] & cones[3] == set(c.wires[32:38])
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
    assert one_side == {110: 808, 112: 102}
    assert counts == {(6, 2, 0, 2, 2, 6): 102}
    assert full['rank_shortening'] == full['shorter'] == 216
    assert full['strict_rejections'] == full['rank_shortening_without_single_replay_gain'] == 216
    assert full['rebuilt_sizes'] == {108: 216, 110: 1856, 112: 432}
    example = tests[1, 131, 254]
    assert example == dict(D=4, V=2, S=6, R=3, A=2, spill=True, rebuilt=108)
    # Also compare with earlier source-span and simultaneous-block tests.
    # The older all-block distinct-value replay can detect this example
    # even though no single-group projection shortens it.
    old_span = blockers.scan(schedule)
    assert old_span['counts'] == dict(source_tests=1648, internal_tests=2592,
                                      displacement_tests=233952)
    old_projection = {key: len(v['violations']) for key, v in sharing.scan(c)['modes'].items()}
    assert old_projection == dict(per_block=16, common=0, identity=0)
    print(json.dumps(dict(selection_bit_order=BLOCKS, old_span=old_span,
                          old_projection_flags=old_projection, one_side_cases=sum(one_side.values()),
                          one_side_sizes=one_side, one_side_spills=[
                              dict(m=m, r=r, E=e, A=a, K=k, b=b, cases=n)
                              for (m, r, e, a, k, b), n in sorted(counts.items())],
                          all_ordered_pairs=full, block_0_example=dict(
                              left_stripes=[0, 1, 7], right_stripes=[1, 2, 3, 4, 5, 6, 7],
                              left_only=tests[1, 131, FULL],
                              right_only=tests[1, FULL, 254], joint=example)), indent=2))


if __name__ == '__main__':
    main()
