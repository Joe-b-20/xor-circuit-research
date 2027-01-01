"""Independent calculation of the quantities in DropSpan.lean and DropReuse.lean, with two controls."""
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
import json
import re
import sys

STRIPE = [0x01010101 << i for i in range(8)]
INPUTS = {1 << i for i in range(32)}


def aes_rows():
    def twice(c, j):
        return ((1 << (8*c + j-1)) if j else 0) ^ ((128 << (8*c)) if (0x1B >> j) & 1 else 0)
    for i in range(32):
        c, j = divmod(i, 8)
        yield (twice(c, j) ^ twice((c+1) % 4, j) ^ (STRIPE[j] ^ (1 << i)))


def pure(x):
    return any(x & ~s == 0 for s in STRIPE)


@dataclass
class Circuit:
    schedule: list
    def __post_init__(self):
        wires = [1 << i for i in range(32)]
        stage = INPUTS.copy()
        parents = {}
        for a,b in self.schedule:
            if not (type(a) is int and type(b) is int and 0 <= a < len(wires) and 0 <= b < len(wires)):
                raise ValueError(f"Invalid operand in gate {len(wires)}")
            u, v = wires[a], wires[b]
            x = u ^ v
            if x in parents or x in INPUTS:
                raise ValueError(f"Non-fresh result at gate {len(wires)}")
            if pure(x) and u in stage and v in stage:
                stage.add(x)
            parents[x] = u,v
            wires.append(x)
        paths = {x:set() for x in wires}
        for i, x in enumerate(aes_rows()):
            if x not in paths:
                raise ValueError(f"Missing MixColumns row {i}")
            paths[x].add(i % 8)
        for x in reversed(parents):
            for u in parents[x]:
                paths[u] |= paths[x]
        box = [stage.copy() for _ in range(8)]
        for j in (1,4):
            for x,(u,v) in parents.items():
                if not x & STRIPE[j] and u in box[j] and v in box[j]:
                    box[j].add(x)
        self.uses = {x: paths[x] | {j-1 for j in (1,4) if j in paths[x] and x in box[j]} for x in wires}
        self.routed = len(stage - INPUTS) + sum(
            x not in box[i] for x in parents for i in self.uses[x])
        self.stage, self.parents, self.wires = stage,parents,wires

    def bound(self, masks):
        lanes = []
        span = {0}
        for x in masks:
            if x == 0 or x not in self.stage or x & STRIPE[7]:
                raise ValueError("Select a nonzero stage mask outside stripe 7")
            i = next(i for i in range(7) if x & STRIPE[i])
            if i in lanes:
                raise ValueError("Choose at most one mask per stripe")
            lanes.append(i)
            span |= {x ^ y for y in span}
        known = {x ^ y for x in self.stage | {0} for y in span}
        clean = INPUTS.copy()
        removed = extra = paid = 0
        shared, local = set(), {}
        reused = []
        ids = {x:i for i,x in enumerate(self.wires)}
        for x,(u,v) in self.parents.items():
            if u in clean and v in clean and any(pure(x ^ a) for a in span):
                clean.add(x)
            if x in self.stage:
                continue
            key = min(x ^ y for y in span)
            uses = self.uses[x]
            prior = local.get(key, set())
            if x in known or u in span or v in span:
                removed += 1
            elif x in clean:
                if key in shared:
                    reused.append([ids[x], "stage"])
                else:
                    paid += 1
            else:
                copies = {i for i in uses if not (
                    i in (1,4) and i-1 in uses and x & STRIPE[i] in span)}
                extra += max(0,len(copies)-1)
                fresh = set() if key in shared else copies - prior
                paid += len(fresh)
                if copies - fresh:
                    reused.append([ids[x],sorted(copies-fresh)])
            if x in clean:
                shared.add(key)
            local[key] = prior | uses
        floor = 88 + removed - 5*len(masks) - extra
        root = len(self.stage - INPUTS)
        refined = 88 + len(self.schedule) - root - paid - 5*len(masks)
        if not floor <= refined <= len(self.schedule):
            raise AssertionError((masks,removed,extra,paid,floor,refined))
        return floor,removed,extra,refined,reused

    def scan(self):
        available = [x for x in self.wires if x and x in self.stage and not (x & STRIPE[7])]
        sizes = []
        for k in range(4):
            tests = []
            for subset in combinations(available,k):
                if len({(x & -x).bit_length() % 8 for x in subset}) != k:
                    continue
                floor,removed,extra,refined,reused = self.bound(subset)
                tests.append((floor,removed,extra,[self.wires.index(x) for x in subset],refined,reused))
            best = max(tests)
            win = max(tests, key=lambda t:(t[4],t[0]))
            delta = max(tests, key=lambda t:(t[4]-t[0],t[4]))
            sizes.append(dict(masks=k, tested=len(tests), strongest_floor=best[0],
                              removed=best[1], extra=best[2], witness_wire_ids=best[3],
                              strongest_with_reuse=win[4],reuse_wire_ids=win[3],
                              improved=sum(t[4]>t[0] for t in tests),
                              largest_improvement=delta[4]-delta[0],
                              example=dict(selected=delta[3],before=delta[0],after=delta[4],
                                           reused=delta[5]) if delta[4]>delta[0] else None))
        return dict(gates=len(self.schedule), stage_gates=len(self.stage)-32,
                    routed_cost=self.routed, tests=sizes)


def witness():
    source = Path(__file__).resolve().parents[1] / 'Witness.lean'
    body = source.read_text().split('def schedule',1)[1].split('def ports',1)[0]
    return [(int(a),int(b)) for a,b in re.findall(r'\((\d+),(\d+)\)',body)]


def injected(s):
    # Rewrite two XORs using one common canceling mask in two different output groups.
    # Compensate their other operands separately. Preserve the original wire numbering by remapping.
    result = [(17,0), (25,0), (1,0)]
    lookup = list(range(32))
    for i,(a,b) in enumerate(s):
        if i in (2,3):
            assert (a,b) == ((17,25) if i == 2 else (17,1))
            result.append((32,33 if i == 2 else 34))
        else:
            result.append((lookup[a],lookup[b]))
        lookup.append(31+len(result))
    return result


if __name__ == '__main__':
    if len(sys.argv) == 2:
        print(json.dumps(Circuit(json.loads(Path(sys.argv[1]).read_text())).scan(),indent=2))
    elif len(sys.argv) == 1:
        s = witness()
        a, b = Circuit(s), Circuit(injected(s))
        assert len(a.schedule) == 88 and len(b.schedule) == 91
        for bad in ([(-1,2)],[(0,1),(1,0)],[]):
            try:
                Circuit(bad)
            except ValueError:
                continue
            raise AssertionError(bad)
        stats = [a.scan(),b.scan()]
        assert a.bound([])[0] == 88
        print(json.dumps(stats,indent=2))
    else:
        raise SystemExit("Usage: python3 checks/span.py [chronological-index-pairs.json]")
