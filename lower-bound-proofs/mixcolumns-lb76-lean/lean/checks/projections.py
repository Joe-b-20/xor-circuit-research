"""Independent integer-mask checks for the two bundled control programs."""
import json
from span import Circuit, STRIPE, aes_rows, injected, witness

def rank(xs):
    pivots = {}
    for x in xs:
        while x:
            hi = x.bit_length() - 1
            if hi not in pivots:
                pivots[hi] = x
                break
            x ^= pivots[hi]
    return len(pivots)

def inspect(schedule):
    c = Circuit(schedule)
    result = []
    for i in range(8):
        b = STRIPE[i] | STRIPE[(i + 1) % 8]
        active = internal = joining = 0
        for x, (y, z) in c.parents.items():
            assert x == y ^ z
            if x & b:
                active += 1
                if y & b and z & b:
                    internal += 1
                elif x not in c.stage:
                    joining += 1
        r = rank(x & ~b for x in aes_rows() if x & b)
        assert r == [7, 7, 10, 10, 7, 7, 19, 15][i]
        project = 21 if i == 7 else 18
        assert internal >= project and joining >= r and active >= internal + joining
        result.append(dict(first=i, second=(i+1)%8, inside=internal, joining=joining,
                           outside_rank=r, minimum=project+r, active=active))
    total = sum(d['active'] for d in result)
    assert total >= sum(d['minimum'] for d in result) == 229
    return dict(gates=len(schedule), routed=c.routed, incidences=total, pairs=result)

if __name__ == '__main__':
    s = witness()
    print(json.dumps([inspect(s), inspect(injected(s))], indent=2))
