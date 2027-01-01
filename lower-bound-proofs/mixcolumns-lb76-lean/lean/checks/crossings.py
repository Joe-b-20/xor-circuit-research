"""Rebuild controls, replay the two request lists, and check the slot counts.

Only Lean supplies proofs. This independent calculation traverses five actual
straight-line programs, including two deliberately expensive stress cases.
"""
import json
from collections import defaultdict
from functools import reduce
from operator import xor
from span import Circuit, STRIPE, aes_rows, witness
from exact_projection import measure, read_example
from forest import reduce_tokens, check_forest

K = STRIPE[0] | STRIPE[3] | STRIPE[7]
J = STRIPE[1] | STRIPE[2]
H = J | STRIPE[4]
targets = list(aes_rows())
wanted = targets[2::8]

def stress(displace):
    """Build all visible outputs from their pure projected roots. Make
    a quiet auxiliary by cancellation, then reuse that auxiliary as an
    edge. Optionally displace the root of one path on both stripes.
    """
    wires = {1 << i: i for i in range(32)}
    ops = []
    def add(x,y):
        z = x^y
        assert z
        if z not in wires:
            wires[z] = 32 + len(ops)
            ops.append([wires[x],wires[y]])
        return z
    def terms(v):
        return [1 << i for i in range(32) if v >> i & 1]
    def make(v):
        return reduce(add, terms(v))
    hub, other = 1, 8
    aux = add(add(hub,2),add(hub,512))
    assert aux == (2^512)
    for j,x in enumerate(wanted):
        y = other
        if j == 0:
            assert x & aux == aux
            y = add(y,aux)
            rest = x ^ aux
        elif j == 1 and displace:
            displacement = 2^4
            root = add(hub,other)
            y = add(hub,add(root,make(displacement)))
            rest = x ^ displacement
        else:
            rest = x
        for bit in terms(rest):
            y = add(y,bit)
        assert add(y,other) == x
    for x in targets:
        if x & K:
            y = make(x & K)
            if x & ~K:
                assert add(y,make(x & ~K)) == x
        else:
            if x not in wires:
                make(x)
    return ops

def summarize(schedule):
    data = measure(schedule)
    c = Circuit(schedule)
    roots = [x for x in c.wires[:32] if x & K]
    entries = {}
    aux, exits, special = set(), set(), set()
    for x,(a,b) in c.parents.items():
        if x & K:
            if a & K and b & K:
                roots.append(x)
            else:
                entries[x] = (a,b) if a & K else (b,a)
        elif x in wanted:
            if a & K:
                exits.add(x)
        elif x & J:
            aux.add(x)
            if a & K:
                special.add(x)
    keys = {x & K for x in roots}
    over = len(roots) - len(keys)
    effective = len({x & (K|H) for x in roots}) - len(keys)
    disagrees = len({x & (K|J) for x in roots}) > len(keys)
    I,A = len(entries),len(aux)
    E = sum(bool(e & H) for _,e in entries.values())
    assert 0 <= effective <= over
    assert I+A+effective >= 16
    assert data['visible']+A >= (49 if data['helpers']<=10 else 47)
    assert data['visible'] >= I + over + (33 if data['helpers']<=10 else 31)
    if not disagrees:
        assert I+A >= 18
        if len(exits)>=2:
            assert E+A>=15
    # Each request is (signature, location). Zero requests are retained
    # on quiet entries for the span calculation.
    q = [(1 << j,x) for j,x in enumerate(wanted)]
    w = []
    known = {0,1,2,4,8}
    remaining = len(exits)
    fees = E+A+4
    def amount():
        return len(known)-5+len(q)+max(0,len(w)+2*remaining-3)+fees-2*remaining
    def combine(L,x):
        s = reduce(xor,(k for k,y in L if y == x),0)
        return s,[(k,y) for k,y in L if y != x]
    for x,(a,b) in reversed(c.parents.items()):
        before = amount()
        if x in entries:
            v,y = entries[x]
            s,w = combine(w,x)
            if s:
                w.append((s,v))
            known.add(s)
            if y & H:
                q.append((s,y))
                fees -= 1
        elif x in wanted or x in aux:
            fees -= 1
            if x in exits:
                remaining -= 1
            if any(y == x for _,y in q):
                s,q = combine(q,x)
                known.add(s)
                (w if a & K else q).extend(((s,a),(s,b)))
        assert amount() <= before
        assert reduce(xor,(k for k,_ in w),0) == 0
    assert remaining == fees == 0
    assert all(x in roots for _,x in w)
    sums = defaultdict(int)
    for k,x in w:
        sums[x&K] ^= k
    assert not any(sums.values())
    for i in range(32):
        if 1<<i & J:
            val = reduce(xor,(k for k,x in w+q if x >> i & 1),0)
            assert val == sum(((x>>i)&1)<<j for j,x in enumerate(wanted))
    return dict(gates=len(schedule),visible=data['visible'],helpers=data['helpers'],
                entries=I,relevant=E,aux=A,extra_aux_exits=len(special),output_exits=len(exits),
                repeated=over,effective=effective,disagreement=disagrees,verified_columns=32)

def roles():
    palettes = reduce_tokens((1,1,2,2,4,4,8,8))
    needs = check_forest()['required']
    masks = defaultdict(set)
    for code in palettes:
        seen = {v for v in range(16) if v.bit_count() <= 1 or code >> v & 1}
        for r in seen:
            if all(i in seen or i^r in seen for i in needs):
                assert seen & {5,10,15} == {r}
                for m in range(256):
                    if all((v ^ (r if m>>t & 1 else 0)) in seen for t,v in enumerate(needs)):
                        a,b = (m&15).bit_count(),(m>>4).bit_count()
                        assert a+b >= 4 and b >= 2 and (b!=2 or a==2)
                        assert r==15 or (1<=a<=3 and a+b<=6 and (b!=4 or a==2))
                        masks[r].add(m)
    assert set(masks) == {5,10,15}
    return {r:len(masks[r]) for r in sorted(masks)}

if __name__ == '__main__':
    programs = {'witness':witness(), 'short':read_example('shortExample'),
                'sharp':read_example('sharp'), 'stable':stress(False), 'shifted':stress(True)}
    controls = {name:summarize(seq) for name,seq in programs.items()}
    assert not controls['stable']['disagreement'] and controls['shifted']['disagreement']
    assert all(controls[k]['extra_aux_exits'] and controls[k]['output_exits']==4
               for k in ('stable','shifted'))
    print(json.dumps(dict(controls=controls,one_slot_mask_counts=roles()),indent=2))
