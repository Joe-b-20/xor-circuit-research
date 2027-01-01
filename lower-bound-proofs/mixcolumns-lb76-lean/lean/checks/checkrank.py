"""Independent numerical replay of Spill.rankPrice on four controls and two synthetic stress tests.

Run python3 checks/checkrank.py from the project directory. Test all 64
selections and every whole-stripe mask containing their required inputs.
"""
from collections import Counter
from functools import reduce
import hashlib
import json
from operator import or_

from bridges import rank, single_bridge
from sharing import BLOCKS, ROWS, SUPPORT, TARGETS, cone, padded, replay, select
from span import Circuit, INPUTS, STRIPE, injected, witness


def evaluate(c, stage, left, right, mask):
    """Emit both images in chronological order, sharing equal results."""
    bank = c.stage | {0}
    assert bank == INPUTS | stage.keys() | {0}
    assert all(x & mask in bank for x in bank)
    known = bank.copy()
    produced = {}
    mixed = []
    erased = paid = changed = local_returns = 0
    for x, (a, b) in c.parents.items():
        if x in bank:
            continue
        u, v, z = a & mask, b & mask, x & mask
        assert z == u ^ v
        live = bool(u and v and z not in bank)
        if x not in right and not live:
            erased += 1
        if x in left and x in right and live and (u != a or v != b):
            changed += 1
            local_returns += int(x == z)
        if x in left and x in right and z and x != z:
            mixed.append(x & ~mask)
            paid += int(live)
        if x in left:
            assert u in known and v in known
            if z not in known:
                assert live
                produced[z] = (u, v)
                known.add(z)
            assert z in known
        if x in right:
            assert a in known and b in known
            if x not in known:
                produced[x] = (a, b)
                known.add(x)
            assert x in known
    assert set(ROWS) <= known
    # replay reconstructs wire indices, checks freshness and recomputes all outputs.
    size = replay(stage, produced)
    dimension = rank(mixed)
    # Check the rank independently by enumerating the reachable sums.
    sums = {0}
    for x in mixed:
        sums |= {x ^ y for y in sums}
    assert len(sums) == 1 << dimension
    assert size + erased <= len(c.schedule) + paid
    assert paid + dimension <= len(mixed)
    assert size + erased + dimension <= len(c.schedule) + len(mixed)
    d = len(mixed) - dimension
    assert 2 * changed <= d * (d + 1)
    assert changed == paid + local_returns
    assert len(mixed) + local_returns <= len(left & right)
    return dict(E=erased, m=len(mixed), r=dimension, K=paid, rebuilt=size)


def scan(schedule):
    c = Circuit(schedule)
    cones = {r: cone(c, r) for r in BLOCKS}
    stage = {x: p for x, p in c.parents.items() if x in c.stage}
    checks = []
    for code in range(1 << len(BLOCKS)):
        chosen = select(code)
        required = reduce(or_, (SUPPORT[r] for r in chosen), 0)
        assert required == reduce(or_, (x for r in chosen for x in TARGETS[r]), 0)
        left = set().union(*(cones[r] for r in chosen))
        right = set().union(*(cones[r] for r in BLOCKS if r not in chosen))
        assert left | right == c.parents.keys() - c.stage
        for bits in range(256):
            mask = sum(s for j, s in enumerate(STRIPE) if bits & (1 << j))
            if required & ~mask:
                continue
            q = evaluate(c, stage, left, right, mask)
            checks.append(dict(cut=code, stripe_bits=bits, **q))
    assert len({q['cut'] for q in checks}) == 64
    short = [q for q in checks if q['rebuilt'] < len(schedule)]
    flagged = [q for q in checks if q['E'] + q['r'] > q['m']]
    assert all(q['rebuilt'] < len(schedule) for q in flagged)
    positive = [q for q in checks if q['r']]
    return dict(
        gates=len(schedule), cuts=64, cases=len(checks),
        positive_rank=len(positive), max_rank=max(q['r'] for q in checks),
        positive_payment=sum(q['K'] > 0 for q in checks),
        rank_shortening=len(flagged),
        violates_normal_form=sum(q['m'] < q['r'] + 2 for q in positive),
        nullity_one_at_least_four=sum(q['m'] == q['r'] + 1 and q['m'] >= 4 for q in positive),
        physical_shortening=sum(q['E'] > q['K'] for q in checks),
        shortened=len(short), distinct_shortened_cuts=len({q['cut'] for q in short}),
        rebuilt_counts=dict(sorted(Counter(q['rebuilt'] for q in checks).items())),
        payment_example=max((q for q in checks if q['K']),
                            key=lambda q: (q['K'], q['rebuilt'], -q['stripe_bits'].bit_count()), default=None),
        rank_example=max(positive, key=lambda q: (q['r'], q['K'], q['E']), default=None),
        shorter_example=min(short, key=lambda q: (q['rebuilt'], -q['r']), default=None),
        cases_sha256=hashlib.sha256(json.dumps(checks, sort_keys=True, separators=(',', ':')).encode()).hexdigest())


def two_chains(schedule):
    """Cancel two three-term signals in blocks 2 and 5.

    The exterior signals are bits 0 and 7 for a block-5 projection.
    The two mixed sums each need a projected XOR in addition to their
    unchanged image on the opposite side. The shorter prefixes do not.
    """
    c = Circuit(schedule)
    gates = [(0, 4), (32, 5), (7, 12), (34, 13)]
    mapping = list(range(32))
    # Inject z into both operands of a chosen output so it cancels.
    use = {c.wires.index(ROWS[i]): (33 if i < 8 else 35) for i in (2, 5, 10, 13)}
    for wire, (a, b) in enumerate(schedule, 32):
        u, v = mapping[a], mapping[b]
        if wire in use:
            z = use[wire]
            u, v = len(gates) + 32, len(gates) + 33
            gates.extend([(mapping[a], z), (mapping[b], z)])
        gates.append((u, v))
        mapping.append(len(gates) + 31)
    return gates


def one_relation(schedule):
    """Four shared mixed gates, but only one exterior dependency for block 5."""
    c = Circuit(schedule)
    gates = [(0, 4), (32, 5), (7, 5), (3, 4)]
    mapping = list(range(32))
    use = {c.wires.index(ROWS[i]): 33 + i // 8 for i in (2, 5, 10, 13, 18, 21)}
    for wire, (a, b) in enumerate(schedule, 32):
        u, v = mapping[a], mapping[b]
        if wire in use:
            z = use[wire]
            u, v = len(gates) + 32, len(gates) + 33
            gates.extend([(mapping[a], z), (mapping[b], z)])
        gates.append((u, v))
        mapping.append(len(gates) + 31)
    return gates


def main():
    original = witness()
    altered = injected(original)
    controls = (original, altered, padded(altered), single_bridge(original))
    result = [scan(s) for s in controls]
    assert [q['gates'] for q in result] == [88, 91, 93, 90]
    assert all(q['cases'] == 910 for q in result)
    assert [(q['rank_shortening'], q['physical_shortening'], q['shortened']) for q in result] == [
        (0, 0, 0), (0, 0, 0), (74, 95, 95), (32, 32, 32)]
    stress = scan(two_chains(original))
    assert stress['gates'] == 100 and stress['cases'] == 910 and stress['max_rank'] == 4
    assert stress['positive_payment'] == 161 and stress['shortened'] == 41
    assert stress['payment_example'] == dict(cut=8, stripe_bits=48, E=0, m=4, r=2, K=2, rebuilt=102)
    example = one_relation(original)
    test = scan(example)
    c = Circuit(example)
    left = cone(c, 5)
    right = set().union(*(cone(c, j) for j in BLOCKS if j != 5))
    stage = {x: p for x, p in c.parents.items() if x in c.stage}
    mask = SUPPORT[5]
    q = evaluate(c, stage, left, right, mask)
    assert q == dict(E=0, m=4, r=3, K=1, rebuilt=105)
    assert test['gates'] == 104 and test['cases'] == 910
    assert test['nullity_one_at_least_four'] > 0
    assert left & right == set(c.wires[32:36])
    test['block_5_minimal_window'] = dict(cut=8, stripe_bits=48, **q)
    print(json.dumps(dict(selection_bit_order=BLOCKS, stripe_bit_order=list(range(8)),
                          controls=result, two_chain_stress=stress, one_relation_stress=test), indent=2))


if __name__ == '__main__':
    main()
