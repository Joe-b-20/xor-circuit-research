"""Independent checks for the quiet circuit, three-stripe charges and demand accounting."""
from collections import Counter
import json
from recheck import INPUTS, MASK, ROWS, LOW, load_pairs, indexed, verify

def stripe(i):
    return 0x01010101 << i

def rows(i):
    return [ROWS[i+8*j] for j in range(4)]

def rank(W):
    basis = {}
    for w in W:
        while w:
            k = w.bit_length()
            if k in basis:
                w ^= basis[k]
            else:
                basis[k] = w
                break
    return len(basis)

def controls(G):
    data = verify(G)
    assert not data['repeats']
    use = set()
    selected = []
    exits = 0
    for a,b in reversed(G):
        k = (a^b)&MASK
        selected.append(k in use)
        if not k and a&MASK:
            exits += 1
            use.add(a&MASK)
    roots = set(LOW)
    seen = Counter(LOW)
    later = paid = 0
    for (a,b),used in zip(G,reversed(selected)):
        k = (a^b)&MASK
        if not k:
            continue
        if a&MASK and b&MASK:
            assert k not in roots
            roots.add(k)
        elif seen[k]>=3:
            later += 1
            paid += int(used)
        seen[k] += 1
    assert 34+data['visible'] <= len(G)+paid
    charges = {}
    for i in [0,1,2,3,5]:
        A = stripe(i)|stripe(i+1)
        B = stripe(i+2)
        C = stripe((i+3)%8)
        U = rows(i+2)+rows(i)[:3]+(rows(i+1)[:3] if i in (2,3) else [])
        T = rows((i+3)%8)
        assert all(x&A and not x&C for x in U)
        assert all(not x&A and (x&B).bit_count()==2 for x in T)
        assert len(set(x&B for x in T))==4
        assert rank(x&~A for x in U)==len(U)
        assert rank(x&C for x in T)==4
        charged = joina = joinb = active = marked = 0
        for a,b in G:
            v = a^b
            if v & (A|B):
                active += 1
            if v&A:
                if a&A and b&A:
                    charged += 1
                else:
                    joina += 1
            elif v&B:
                marked += 1
                if not a&A and not b&A and (not a&B or not b&B):
                    joinb += 1
        assert charged >= 18 and joina+joinb >= len(U)+4
        assert marked >= 4+joinb and active == charged+joina+marked
        assert active >= 26+len(U)
        charges[str(i)+str(i+1)+str(i+2)] = [active,26+len(U)]
    return dict(data, cancellations=exits, late=later, demanded=paid, triples_observed_and_lower=charges)

def quiet():
    G=load_pairs("QuietWitness.lean","witness")[::-1]
    goals=rows(2)+rows(5)+rows(6)
    assert len(set(goals))==12 and set(goals)==set(x for x in ROWS if not x&MASK)
    depth = {x:0 for x in INPUTS}
    for a,b in G:
        assert not (a|b)&MASK
        assert a in depth and b in depth and a^b not in depth
        depth[a^b] = 1+max(depth[a],depth[b])
    assert len(G)==34 and all(t in depth for t in goals)
    assert len(set(t for t in INPUTS if any(t&y for y in goals)))==20
    # Exhaustive Boolean simulation by packing 2^20 assignments in each Python integer.
    terms = [x for x in INPUTS if not x&MASK]
    n = 1<<len(terms)
    bits = {x:(((1<<n)-1)//((1<<(1<<j))+1))<<(1<<j) for j,x in enumerate(terms)}
    for a,b in G:
        bits[a^b] = bits[a]^bits[b]
    for t in goals:
        expected = 0
        for x in terms:
            if t&x:
                expected ^= bits[x]
        assert bits[t]==expected
    return dict(gates=len(G), depth=max(depth.values()),inputs=len(terms),rows=len(goals),assignments_checked=n)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    print(json.dumps(dict(quiet=quiet(), witness88=controls(list(indexed())),
                    lift=controls(load_pairs("Lift34.lean","lift34")[::-1])),indent=2,sort_keys=True))
