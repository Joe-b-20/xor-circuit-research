"""An active source that passes the older span test but fails obstructSpan."""
import json
from blockers import (Circuit, INPUTS, BLOCKS, TARGETS, cone, outside, rank,
                      rebuild, reduce_by, span_basis, witness)
from sharing import ROWS

old = witness()
assert Circuit(old).wires.index(ROWS[13]) == 100
new, mapping = [], list(range(32))
for i, (a, b) in enumerate(old, 32):
    if i == 100:
        new.extend([(a, 20), (b, 20), (100, 101)])
    else:
        new.append((mapping[a], mapping[b]))
    mapping.append(31 + len(new))

c = Circuit(new)
cones = {r: cone(c, r) for r in BLOCKS}
out = outside(c, cones, [5])
free = INPUTS | {0} | out.keys()
remnant = {x: p for x, p in c.parents.items() if x not in out}
sources = {x for pair in remnant.values() for x in pair if x in free}
targets = TARGETS[5]
ids = {x: i for i, x in enumerate(c.wires)}
u = c.wires[20]
assert u in sources
before = rank(sources | targets)
old_flags = [ids[x] for x in sources if rank((sources - {x}) | targets) < before]
assert not old_flags
blocked = {y for y in sources if (y ^ u) not in free}
basis = span_basis(targets | blocked)
assert reduce_by(basis, u)
size = rebuild(out, remnant, free, targets, sources, basis, u)
print(json.dumps(dict(gates=len(new), selected=[5], old_span_flags=old_flags,
                      test_source_id=20, old_rank=before,
                      blocker_rank=len(basis), with_source=rank(targets | blocked | {u}),
                      removed_pairs=sorted([ids[y], ids[y ^ u]] for y in sources - blocked if y != u),
                      actual_rebuilt=size), indent=2))
