"""Independent cone and distinct-value checks for the two witnesses and one negative example.

Run python3 checks/sharing.py. Selection bit i represents BLOCKS[i].
A violation of the necessary lower bound for a *least* circuit is a
constructive shortening of the circuit under test.
"""
import json
from functools import reduce
from operator import or_

from span import Circuit, INPUTS, STRIPE, aes_rows, injected, witness

BLOCKS = (0, 2, 3, 5, 6, 7)
BLOCK_OF = (0, 0, 2, 3, 3, 5, 6, 7)
ALL = (1 << 32) - 1
ROWS = tuple(aes_rows())
TARGETS = {r: {x for i, x in enumerate(ROWS) if BLOCK_OF[i % 8] == r} for r in BLOCKS}
SUPPORT = {r: sum(s for s in STRIPE if any(x & s for x in TARGETS[r])) for r in BLOCKS}
MODES = ("per_block", "common", "identity")


def select(code):
    return [r for i, r in enumerate(BLOCKS) if (code >> i) & 1]


def cone(c, r):
    """Raw ancestry, including canceling terms. Retain only nonstage gates."""
    reached = TARGETS[r].copy()
    for x in reversed(c.parents):
        if x in reached:
            reached.update(c.parents[x])
    return reached - c.stage


def outside(c, cones, chosen):
    # Gates paid by the stage or by at least one unselected output.
    needed = c.stage.union(*(cones[r] for r in BLOCKS if r not in chosen))
    return {x: pair for x, pair in c.parents.items() if x in needed}


def offer(c, values, r, mask):
    """Check an offer using only zero and stage wires as initial values."""
    known = c.stage | {0}
    seen = known.copy()
    for x, (a, b) in c.parents.items():
        if x not in values:
            continue
        u, v, z = a & mask, b & mask, x & mask
        assert u in seen and v in seen and u ^ v == z
        if u and v and z not in known:
            yield x, z, u, v
            seen.add(z)
        assert z in seen
    assert TARGETS[r] <= seen


def distinct_new(free, basket):
    """Schedules here are chronological, so preserve the first producer."""
    new, reused, repeated = {}, [], []
    for source, value, a, b in basket:
        if value in free:
            reused.append((source, value))
        elif value in new:
            repeated.append((source, value))
        else:
            new[value] = (a, b)
    assert set(new) == {v for _, v, _, _ in basket} - free
    return new, reused, repeated


def replay(out, new):
    """Rebuild a fresh schedule and check all 32 exact AES output masks."""
    ids = {1 << i: i for i in range(32)}
    schedule = []
    for gates in (out, new):
        for x, (a, b) in gates.items():
            assert x == a ^ b and a in ids and b in ids and x not in ids
            ids[x] = 32 + len(schedule)
            schedule.append((ids[a], ids[b]))
    Circuit(schedule)
    return len(schedule)


def evaluate(c, cones, chosen, mode):
    out = outside(c, cones, chosen)
    alone = len(c.schedule) - len(out)
    free = INPUTS | {0} | set(out)
    assert c.stage <= free
    common = reduce(or_, (SUPPORT[r] for r in chosen), 0)
    masks = {r: {"per_block": SUPPORT[r], "common": common, "identity": ALL}[mode]
             for r in chosen}
    basket = [item for r in chosen for item in offer(c, cones[r], r, masks[r])]
    new, reused, repeated = distinct_new(free, basket)
    rebuilt = replay(out, new)
    assert rebuilt == len(out) + len(new)
    ids = {x: i for i, x in enumerate(c.wires)}
    return dict(blocks=chosen, outside=len(out), alone=alone, bill=len(basket),
                cost=len(new), rebuilt=rebuilt, gates_saved=alone-len(new),
                reuse_wire_ids=[[ids[x], ids[y]] for x, y in reused],
                duplicate_values=[f"0x{v:08x}" for _, v in repeated])


def scan(c):
    cones = {r: cone(c, r) for r in BLOCKS}
    # Independent cross-check against span.py. Its auxiliary uses at 0 and 3
    # only borrow from 1 and 4, so they preserve the coarser block assignments.
    for r in BLOCKS:
        assert cones[r] == {x for x in c.parents if x not in c.stage and
                            any(BLOCK_OF[i] == r for i in c.uses[x])}
    stats = {}
    for mode in MODES:
        tests = [evaluate(c, cones, select(k), mode) for k in range(64)]
        violations = [k for k, q in enumerate(tests) if q["cost"] < q["alone"]]
        compressed = [q for q in tests if q["bill"] > q["cost"]]
        decisive = [q for q in compressed if q["cost"] < q["alone"] <= q["bill"]]
        best = max(decisive or compressed or tests,
                   key=lambda q: (q["gates_saved"], q["bill"] - q["cost"], -len(q["blocks"])))
        stats[mode] = dict(tested=len(tests), violations=violations,
                           cheaper_than_bill=len(compressed),
                           newly_exposed_violations=len(decisive),
                           example=best if compressed or violations else None,
                           costs=[q["cost"] for q in tests])
        if mode == "identity":
            assert all(q["cost"] == q["alone"] for q in tests)
    return dict(gates=len(c.schedule), stage_gates=len(c.stage-INPUTS),
                cone_sizes=[len(cones[r]) for r in BLOCKS],
                alone=[len(c.parents) - len(outside(c, cones, select(k))) for k in range(64)],
                modes=stats)


def padded(schedule):
    # Replace the first byte's output bit 7, a XOR b, by
    # (a XOR input[0]) XOR (b XOR input[0]). Preserve all later references.
    row_id = Circuit(schedule).wires.index(ROWS[7])
    mapping = list(range(32))
    result = []
    for i, (a, b) in enumerate(schedule, 32):
        if i == row_id:
            start = 32 + len(result)
            result.extend([(mapping[a], 0), (mapping[b], 0), (start, start + 1)])
        else:
            result.append((mapping[a], mapping[b]))
        mapping.append(31 + len(result))
    return result


def main():
    original = witness()
    altered = injected(original)
    controls = [scan(Circuit(s)) for s in (original, altered, padded(altered))]
    print(json.dumps(dict(selection_bit_order=BLOCKS,
                          support_stripes=[[i for i, s in enumerate(STRIPE) if SUPPORT[r] & s]
                                           for r in BLOCKS],
                          controls=controls), indent=2))
    assert [c["gates"] for c in controls] == [88, 91, 93]
    assert all(not c["modes"][m]["violations"] for c in controls[:2] for m in MODES)
    assert controls[1]["modes"]["identity"]["cheaper_than_bill"] > 0
    for mode in ("per_block", "common"):
        assert controls[2]["modes"][mode]["newly_exposed_violations"] > 0


if __name__ == "__main__":
    main()
