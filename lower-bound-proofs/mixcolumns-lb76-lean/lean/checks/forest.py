"""Independent checks on four-path forests, projected ranks and control circuits."""
from itertools import combinations, permutations
from functools import lru_cache
import json
from span import Circuit, STRIPE, aes_rows, witness
from exact_projection import read_example, measure
from projections import rank

A = STRIPE[0] | STRIPE[3] | STRIPE[7]
D = (1 << 32) - 1 - A
rows = list(aes_rows())
quiet = [rows[i+8*j] for i in (2,5,6) for j in range(4)]
assert set(quiet) == {x for x in rows if not x&A}
def tag(x):
    return (x&STRIPE[5]) | ((x^(x>>8)^(x>>16)^(x>>24)) & 0x44)

def span(vs):
    s = {0}
    for v in vs:
        s |= {x^v for x in s}
    return s

def counts():
    ts = [tag(x) for x in quiet]
    basis = sorted(set(ts))
    assert len(basis)==9 and rank(basis)==6
    res=[]
    for i in range(7):
        spaces = [span(q) for q in combinations(basis,i)]
        f = lambda vs: max(sum(t in u for t in vs) for u in spaces)
        res.append([i,f(ts),f(ts[4:])])
    assert res==[[0,0,0],[1,4,1],[2,5,2],[3,6,4],[4,8,6],[5,10,8],[6,12,8]]
    return res

@lru_cache(None)
def reduce_tokens(tokens):
    """Remove any two and return their XOR if nonzero.
    Collect all possible sets of new non-singleton signatures."""
    if not tokens:
        return {0}
    assert len(tokens)>=2
    out=set()
    for i,j in combinations(range(len(tokens)),2):
        u = tokens[i]^tokens[j]
        rem = [v for k,v in enumerate(tokens) if k not in (i,j)]
        if u:
            rem.append(u)
        new = (1<<u) if u.bit_count()>1 else 0
        out.update(new|sig for sig in reduce_tokens(tuple(sorted(rem))))
    return out

def check_forest():
    forest=reduce_tokens((1,1,2,2,4,4,8,8))
    signatures=[sum(((r>>i)&1)<<j for j,r in enumerate(quiet[:4]))
                for t in [1,2] for i in range(t,32,8)]
    assert len(set(signatures))==8 and all(x.bit_count()>=2 for x in signatures)
    need=sum(1<<x for x in signatures)
    cap=max(s.bit_count() for s in forest)
    covered=max((s&need).bit_count() for s in forest)
    assert cap==5 and covered<=5
    return dict(signature_sets=len(forest),max_shared=cap,required=signatures,
                max_required_shared=covered,states=reduce_tokens.cache_info().currsize)

def check_feedback():
    """All XOR feedback matrices consistent with some strict order of the rows."""
    mats=set()
    for order in permutations(range(4)):
        for pattern in range(64):
            cols=[0]*4
            for k,(earlier,later) in enumerate(combinations(order,2)):
                if pattern & (1<<k):
                    cols[earlier] |= 1<<later
            mats.add(tuple(cols))
    assert len(mats)==543
    need = check_forest()['required']
    max_units=0
    for cols in sorted(mats):
        def image(v):
            y=v
            for i,c in enumerate(cols):
                if v&(1<<i):
                    y ^= c
            return y
        assert len({image(v) for v in range(16)})==16
        units={image(v) for v in need if image(v).bit_count()==1}
        paid={1<<i for i,c in enumerate(cols) if c}
        assert units <= paid
        max_units=max(max_units,len(units))
    return dict(acyclic_matrices=len(mats),max_unit_images=max_units)

def inspect(seq):
    c=Circuit(seq)
    stats=measure(seq)
    sources=[a if not a&A else b for x,(a,b) in c.parents.items() if x&A and not (a&A and b&A)]
    ext=[x&D for x in rows if x&A]
    assert rank(ext)==14 and all(not tag(x) for x in ext)
    S=span(map(tag,sources))
    assert rank(sources)==14+rank(S)
    touched=[x for x,(a,b) in c.parents.items() if (a|b)&A]
    assert all(tag(x) in S for x in touched)
    assert stats['visible']>=len(sources)+(33 if stats['helpers']==10 else 31)
    high_only = [x for x,(a,b) in c.parents.items()
                 if x&A and (a&A) and (b&A) and not (x&(STRIPE[0]|STRIPE[3]))]
    assert stats['live']+len(sources)+len(high_only)==stats['visible']
    return dict(gates=len(seq),routed=c.routed, high_only=len(high_only),visible=stats['visible'],helpers=stats['helpers'],
                entries=len(sources),entry_rank=rank(sources),extra_rank=rank(S),
                covered=sum(tag(x) in S for x in quiet),cancellations=sum(x in touched for x in quiet))

if __name__=='__main__':
    print(json.dumps(dict(coverage=counts(),forest=check_forest(),feedback=check_feedback(),
        controls=[inspect(s) for s in (witness(),read_example('shortExample'),read_example('sharp'))]),indent=2))
