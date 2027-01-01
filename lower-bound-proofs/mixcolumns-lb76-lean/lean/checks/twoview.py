"""Independent two-view reconstruction on actual MixColumns schedules.

Run python3 checks/twoview.py from the project root. The tests cover every
ordered split of the six blocks and every pair of covering whole-stripe
windows, including empty groups. Compare against identity on one side
using the same split and windows. The strict D < A test is necessary for
the selected minimum when a nonstage ancestor spills. It need not hold
for these deliberately nonminimal controls.
"""
from collections import Counter
from functools import reduce
import hashlib
import json
from operator import or_

from bridges import rank, single_bridge
from checkrank import one_relation, two_chains
from sharing import ALL, BLOCKS, ROWS, SUPPORT, TARGETS, cone, padded, replay, select
from span import Circuit, INPUTS, STRIPE, injected, witness

WINDOWS = [sum(s for j, s in enumerate(STRIPE) if b & (1 << j)) for b in range(256)]
FULL = len(WINDOWS) - 1


def splits():
    """Enumerate all legal ordered pairs directly from the AES rows."""
    required = []
    for code in range(1 << len(BLOCKS)):
        selected = select(code)
        rows = reduce(or_, (x for r in selected for x in TARGETS[r]), 0)
        assert rows == reduce(or_, (SUPPORT[r] for r in selected), 0)
        required.append([b for b, mask in enumerate(WINDOWS) if not rows & ~mask])
    for code in range(1 << len(BLOCKS)):
        for i in required[code]:
            for j in required[63 ^ code]:
                assert WINDOWS[i] | WINDOWS[j] == ALL
                yield code, i, j


def inject(schedule, start, row_mask):
    """Inject a wire into both operands of an output so its value cancels."""
    base = Circuit(schedule)
    gates = list(start)
    mapping = list(range(32))
    masks = {base.wires.index(ROWS[row]): z for row, z in row_mask.items()}
    for wire, (a, b) in enumerate(schedule, 32):
        u, v = mapping[a], mapping[b]
        if wire in masks:
            z = masks[wire]
            gates.extend([(u, z), (v, z)])
            u, v = 30 + len(gates), 31 + len(gates)
        gates.append((u, v))
        mapping.append(31 + len(gates))
    return gates


def one_root(schedule):
    """One shared gate becomes a free input in each of the two views."""
    return inject(schedule, [(0, 4)], {0: 32, 5: 32})


def four_roots(schedule):
    """Four independent roots disappear, two children each get two copies.

    For B={0}, M={0,1,7}, N={1,...,7} the joint rank is 4. The old
    one-sided ranks are 3 and 2, so blindly adding them would overcount.
    """
    gates = [(0, 4), (0, 20), (8, 4), (8, 2), (32, 1), (35, 7)]
    masks = {byte * 8 + pos: z for byte, z in enumerate((36, 33, 34, 37))
             for pos in (0, 5)}
    return inject(schedule, gates, masks)


def evaluate(c, stage, left, right, m, n):
    """Rebuild projected operands in chronological order, sharing results."""
    bank = c.stage | {0}
    assert INPUTS | stage.keys() | {0} == bank
    assert all(x & m in bank and x & n in bank for x in bank)
    known = bank.copy()
    new = {}
    labels = []
    entries = []
    debt = value_copies = changed = spill = 0
    for x, (a, b) in c.parents.items():
        if x in bank:
            continue
        active = []
        for group, mask in ((left, m), (right, n)):
            if x not in group:
                continue
            u, v, z = a & mask, b & mask, x & mask
            assert u in known and v in known and u ^ v == z
            spill += int(z != x)
            live = bool(u and v and z not in bank)
            if live:
                active.append((u, v, z))
            if z not in known:
                assert live
                new[z] = (u, v)
                known.add(z)
        debt += int(not active)
        if len(active) == 2:
            changed += int(active[0][:2] != active[1][:2])
            value_copies += int(active[0][2] != active[1][2])
        # A crossing is a carrier if its two images are nonzero and differ.
        if x in left and x in right and x & m and x & n and x & m != x & n:
            label = x & ~(m & n)
            assert label == (x & m) ^ (x & n)
            labels.append(label)
            if not (a & m and a & n and b & m and b & n):
                entries.append(label)
    assert set(ROWS) <= known
    size = replay(stage, new)
    dimension = rank(labels)
    # The entries alone must span the joint exterior. Enumerate their span
    # independently of Gaussian elimination for these small controls.
    span = {0}
    for x in entries:
        span |= {x ^ y for y in span}
    assert len(span) == 1 << dimension and set(labels) <= span
    assert value_copies <= changed
    assert value_copies + len(entries) <= len(labels)
    assert value_copies + dimension <= len(labels)
    assert size + debt <= len(c.schedule) + value_copies
    assert size + debt + dimension <= len(c.schedule) + len(labels)
    d = len(labels) - dimension
    assert 2 * changed <= d * (d + 1)
    return dict(D=debt, V=value_copies, S=len(labels), R=dimension,
                A=changed, spill=bool(spill), rebuilt=size)


def scan(schedule, pairs):
    c = Circuit(schedule)
    stage = {x: p for x, p in c.parents.items() if x in c.stage}
    cones = {r: cone(c, r) for r in BLOCKS}
    sides = [set().union(*(cones[r] for r in select(k))) for k in range(64)]
    tests = {}
    for code, i, j in pairs:
        left, right = sides[code], sides[63 ^ code]
        assert left | right == c.parents.keys() - c.stage
        q = evaluate(c, stage, left, right, WINDOWS[i], WINDOWS[j])
        assert q['S'] <= len(left & right)
        tests[code, i, j] = q
    assert len(tests) == len(pairs)
    both_only = 0
    for (code, i, j), q in tests.items():
        assert q == tests[63 ^ code, j, i]
        if q['D'] + q['R'] > q['S']:
            assert q['rebuilt'] < len(schedule)
            if min(tests[code, i, FULL]['rebuilt'], tests[code, FULL, j]['rebuilt']) >= len(schedule):
                both_only += 1
    cases = list(tests.values())
    digest = hashlib.sha256(json.dumps(list(tests.items()), sort_keys=True,
                                       separators=(',', ':')).encode()).hexdigest()
    stats = dict(gates=len(schedule), cases=len(tests),
                 positive_joint_rank=sum(q['R'] > 0 for q in cases),
                 maximum_joint_rank=max(q['R'] for q in cases),
                 rank_shortening=sum(q['D'] + q['R'] > q['S'] for q in cases),
                 payment_shortening=sum(q['D'] > q['V'] for q in cases),
                 strict_rejections=sum(q['spill'] and q['D'] >= q['A'] for q in cases),
                 rank_shortening_without_single_replay_gain=both_only,
                 shorter=sum(q['rebuilt'] < len(schedule) for q in cases),
                 rebuilt_sizes=dict(sorted(Counter(q['rebuilt'] for q in cases).items())),
                 sha256=digest)
    return stats, tests


def main():
    pairs = list(splits())
    assert len(pairs) == 2504
    base = witness()
    altered = injected(base)
    schedules = (base, altered, padded(altered), single_bridge(base),
                 two_chains(base), one_relation(base), one_root(base), four_roots(base))
    controls = []
    examples = []
    for schedule in schedules:
        stats, tests = scan(schedule, pairs)
        controls.append(stats)
        if len(controls) > 6:
            # Project block 0 onto stripes 0,1,7. Project the other five
            # blocks onto 1 through 7. Compare each single-side run.
            i, j = 131, 254
            left, right, joint = tests[1, i, FULL], tests[1, FULL, j], tests[1, i, j]
            assert left['rebuilt'] >= len(schedule) and right['rebuilt'] >= len(schedule)
            assert joint['D'] + joint['R'] > joint['S']
            examples.append(dict(gates=len(schedule), block_mask=1, left_stripes=i, right_stripes=j,
                                 left_only=left, right_only=right, joint=joint))
    assert [s['gates'] for s in controls] == [88, 91, 93, 90, 100, 104, 93, 110]
    assert examples[0]['joint']['rebuilt'] == 92
    assert examples[1]['joint'] == dict(D=4, V=2, S=6, R=4, A=2, spill=True, rebuilt=108)
    assert examples[1]['left_only']['rebuilt'] == examples[1]['right_only']['rebuilt'] == 112
    print(json.dumps(dict(selection_bit_order=BLOCKS, stripe_bit_order=list(range(8)),
                          ordered_splits=64, cases_per_schedule=len(pairs),
                          controls=controls, examples=examples), indent=2))


if __name__ == '__main__':
    main()
