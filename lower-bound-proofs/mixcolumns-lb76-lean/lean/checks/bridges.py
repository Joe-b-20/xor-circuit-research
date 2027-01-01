"""Check active remnant sources for every cut of the six output blocks.

Run python3 checks/bridges.py. A cut code uses bit i for BLOCKS[i].
Counts are source and selection pairs, with a source counted once per cut.
"""
import json
from collections import Counter
from functools import reduce
from operator import or_

from sharing import BLOCKS, ROWS, TARGETS, SUPPORT, cone, outside, padded, replay, select
from span import Circuit, INPUTS, injected, witness


def rank(vectors):
    """Binary row rank using the highest occupied bit as each pivot."""
    basis = {}
    for x in vectors:
        while x:
            bit = x.bit_length() - 1
            if bit not in basis:
                basis[bit] = x
                break
            x ^= basis[bit]
    return len(basis)


def delete_source(out, remnant, source):
    # Substitute zero only at the selected side, leaving all outside computations intact.
    free = INPUTS | {0} | out.keys()
    image = {x: x for x in free}
    image[source] = 0
    new = {}
    for x, (a, b) in remnant.items():
        u, v = image[a], image[b]
        y = image[x] = u ^ v
        if y not in free and y not in new:
            assert u and v
            new[y] = (u, v)
    assert set(ROWS) <= free | new.keys()
    # Rebuild an indexed circuit and verify all 32 MixColumns outputs.
    size = replay(out, new)
    assert size < len(out) + len(remnant)
    return size


def single_bridge(schedule):
    """Connect blocks 2 and 5 via one mixed wire, canceled at output 117."""
    c = Circuit(schedule)
    x = c.wires[52]
    assert c.parents[x] == (c.wires[33], c.wires[43])
    assert x not in c.stage and set(c.parents[x]) <= c.stage
    assert [r for r in BLOCKS if x in cone(c, r)] == [2]
    assert x & SUPPORT[5] == 0 and c.wires[117] in TARGETS[5]
    mapping = list(range(32))
    result = []
    for i, (a, b) in enumerate(schedule, 32):
        if i == 117:
            assert (a, b) == (107, 62)
            first = len(result) + 32
            result.extend([(mapping[a], 52), (mapping[b], 52), (first, first + 1)])
        else:
            result.append((mapping[a], mapping[b]))
        mapping.append(31 + len(result))
    altered = Circuit(result)
    assert [r for r in BLOCKS if x in cone(altered, r)] == [2, 5]
    return result


def scan(schedule):
    c = Circuit(schedule)
    ids = {x: i for i, x in enumerate(c.wires)}
    cones = {r: cone(c, r) for r in BLOCKS}
    bridges = Counter()
    independent, outside_support = [], []
    total = eligible = 0
    for code in range(64):
        chosen = select(code)
        targets = set().union(*(TARGETS[r] for r in chosen))
        support = reduce(or_, (SUPPORT[r] for r in chosen), 0)
        assert support == reduce(or_, targets, 0)
        out = outside(c, cones, chosen)
        remnant = {x: p for x, p in c.parents.items() if x not in out}
        free = INPUTS | {0} | out.keys()
        sources = {x for pair in remnant.values() for x in pair if x in free}
        shared = set().union(*(cones[r] for r in chosen)) & out.keys()
        assert shared.isdisjoint(c.stage)
        assert sources - c.stage - {0} <= shared
        assert replay(out, remnant) == len(schedule)
        bridges[len(shared)] += 1
        total += len(sources)
        if len(shared) <= 1:
            eligible += len(sources)
        dimension = rank(sources | targets)
        for x in sorted(sources):
            # Keep x in the target set if the same mask is itself an output.
            other = rank((sources - {x}) | targets)
            if other < dimension:
                size = delete_source(out, remnant, x)
                independent.append((code, ids[x], size))
            if len(shared) <= 1 and x & ~support:
                if len(schedule) == 90:
                    assert shared == {x} and ids[x] == 52
                    assert (code, 52, 88) in independent
                outside_support.append((code, ids[x]))
    example = None
    if independent:
        code, wire, size = independent[0]
        example = dict(blocks=select(code), wire_id=wire, mask=f"0x{c.wires[wire]:08x}",
                       gates_after_deletion=size)
    return dict(gates=len(schedule), selections=64, source_tests=total,
                selections_by_shared_gate_count=dict(sorted(bridges.items())),
                span_failures=len(independent),
                span_failure_codes=sorted({k for k, _, _ in independent}),
                support_tests=eligible, support_failures=len(outside_support),
                support_failure_codes=sorted({k for k, _ in outside_support}),
                failing_wire_ids=sorted({w for _, w, _ in independent} |
                                        {w for _, w in outside_support}),
                example=example)


if __name__ == "__main__":
    original = witness()
    altered = injected(original)
    controls = (original, altered, padded(altered), single_bridge(original))
    results = [scan(s) for s in controls]
    print(json.dumps(dict(selection_bit_order=BLOCKS, controls=results), indent=2))
    assert [(s["gates"], s["span_failures"], s["support_failures"])
            for s in results] == [(88, 0, 0), (91, 0, 0), (93, 16, 8), (90, 12, 12)]
    assert results[3]["selections_by_shared_gate_count"] == {0: 32, 1: 32}
