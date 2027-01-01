"""Evaluate the three physical circuits on 32 basis columns, then count projected gates."""
from pathlib import Path
import re
import json
from span import Circuit, STRIPE, witness, aes_rows

ROOT = Path(__file__).resolve().parents[1]
A = STRIPE[0] | STRIPE[3]
H = STRIPE[7]
Q = STRIPE[1] | STRIPE[2] | STRIPE[4]
T = {0x33,0x66,0xcc,0x99,0x3e,0x6d,0xcb,0x97}

def read_example(name):
    text = (ROOT / 'SharpTen.lean').read_text()
    body = text.split('def '+name+' : List Gate := [', 1)[1].split(']',1)[0]
    gates = re.findall(r'\((0x[0-9a-f]+),(0x[0-9a-f]+)\)',body)
    table = {1<<i:i for i in range(32)}
    schedule = []
    for a,b in reversed(gates):
        x,y = int(a,16),int(b,16)
        assert x in table and y in table and x^y not in table
        schedule.append((table[x],table[y]))
        table[x^y] = len(table)
    return schedule

def mix(z):
    v = list(z.to_bytes(4,'little'))
    out = []
    for i,x in enumerate(v):
        y = v[(i+1)%4]
        d = x ^ y
        double = ((d<<1)&255) ^ (0x1b if d&128 else 0)
        out.append(double ^ y ^ v[(i+2)%4] ^ v[(i+3)%4])
    return int.from_bytes(out,'little')

def nib(i,x):
    return sum(((x>>(i+8*j))&1)<<j for j in range(4))

def measure(schedule):
    c = Circuit(schedule)
    ports = [c.wires.index(x) for x in aes_rows()]
    for k in range(32):
        bits = [int(i==k) for i in range(32)]
        for i,j in schedule:
            bits.append(bits[i]^bits[j])
        assert sum(bits[port]<<i for i,port in enumerate(ports)) == mix(1<<k)
    live = [x for x,(u,v) in c.parents.items() if x&A and u&(A|H) and v&(A|H)]
    helper = [x for x in live if not any(nib(3-i,x)==0 and
              16*nib(7,x)+nib(i,x) in T for i in (0,3))]
    feed = [x for x,(u,v) in c.parents.items() if x&A and not (u&(A|H) and v&(A|H))]
    stray = [x for x in c.parents if not x&A and x&Q and x&H]
    visible = [x for x in c.parents if x&(A|H)]
    assert len(helper)>=10 and len(live)>=26 and len(visible)>=44
    return dict(gates=len(schedule),checked_basis_columns=32,helpers=len(helper),
                terminals=len(live)-len(helper),live=len(live),feed=len(feed),
                stray=len(stray),pressure=len(live)+len(feed)+len(stray),visible=len(visible))

if __name__ == '__main__':
    data = dict(witness=measure(witness()),shortExample=measure(read_example('shortExample')),
                sharp=measure(read_example('sharp')))
    assert [c['gates'] for c in data.values()]==[88,103,106]
    assert [c['helpers'] for c in data.values()]==[13,10,10]
    assert data['sharp']['pressure']==37
    print(json.dumps(data,indent=2))
