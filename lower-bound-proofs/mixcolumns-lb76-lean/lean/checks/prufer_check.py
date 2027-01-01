"""Independent finite check of two rooted trees for AES stripes 1 and 2.

Run with Python 3.10 or later. The low four bits are stripe 1 and the
high four bits are stripe 2. An entry edge has exactly one unit label
and each unit is used exactly once. A second root has displacement d
supported on labels in the first tree, as required by causal generation.
Each of the four column-2 exits must be the XOR of two vertex values.

This program checks the finite model. It does not verify the reduction
of an unrestricted circuit to that model.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from json import dumps

EXITS = (0xE3, 0xD6, 0xBC, 0x79)
VISIBLE = (14, 13, 11, 7, 0x30, 0x60, 0xC0, 0x90)
ALL = 255


def trees(mask):
    """Enumerate every rooted tree with the given edge labels exactly once.

    Give each nonroot vertex the name of its incoming label. Decode
    every Prüfer word with the root last in the order on names. Leaf
    deletion then never removes the root. Reversing the deletion order
    gives all vertex values by XOR along the unique root paths.
    """
    labels = [1 << i for i in range(8) if mask >> i & 1]
    root = len(labels)
    if root == 0:
        yield (0,)
        return
    n = root + 1
    for code in product(range(n), repeat=n - 2):
        count = [0] * n
        for index in code:
            count[index] += 1
        edges = []
        for parent in code + (root,):
            leaf = count.index(0)
            edges.append((leaf, parent))
            count[leaf] = -1
            count[parent] -= 1
        values = [0] * n
        for child, parent in reversed(edges):
            values[child] = values[parent] ^ labels[child]
        yield tuple(values)


def differences(values, y):
    return any((v ^ y) in values for v in values)


def forests():
    """Split edge labels by root. Work relative to the second root in Q.

    If a demand y uses both sets of labels, it must cross the roots.
    Its Q endpoint relative to the second root must equal y & mask_Q.
    For a demand supported entirely on one side, first allow any pair
    from that side. If no pair works, the demand must also cross.
    A forced crossing bounds d to at most nine candidates.
    """
    for first in range(ALL + 1):
        second = ALL ^ first
        mixed = [y for y in EXITS if (y & first) and (y & second)]
        only_q = [y for y in EXITS if y & second == y]
        only_p = [y for y in EXITS if y & first == y]
        # A mixed demand's nonzero Q projection must be a vertex.
        # Every subset of nonroot vertices is linearly independent.
        needed = {y & second for y in mixed}
        if len(needed) > second.bit_count():
            continue
        eligible = []
        for q in trees(second):
            if not all(x in q for x in needed):
                continue
            force = mixed.copy()
            for y in only_q:
                if not differences(q, y):
                    if y not in q:
                        break
                    force.append(y)
            else:
                eligible.append((q, force))
        if not eligible:
            continue
        for p in trees(first):
            pending = [y for y in only_p if not differences(p, y)]
            for q, force in eligible:
                crossing = force + pending
                if not crossing:
                    candidates = (d for d in range(256) if d & second == 0)
                else:
                    start = crossing[0] & first
                    candidates = (x ^ start for x in p)
                for d in candidates:
                    if all(((y & first) ^ d) in p for y in crossing[1:]):
                        yield p, q, d


def weight(character, words):
    return sum((character & v).bit_count() & 1 for v in words)


def main():
    target_cost = [weight(c, VISIBLE) for c in range(256)]
    histogram, parity, splits = Counter(), Counter(), Counter()
    records = set()
    best = 100
    witness = None
    for p, q, d in forests():
        readings = p[:-1] + tuple(v ^ d for v in q[:-1])
        vertices = set(readings) | {0, d}
        assert len(readings) == 8
        assert all(differences(vertices, y) for y in EXITS)
        span = {0}
        for x in readings:
            span |= {u ^ x for u in span}
        assert len(span) == 256
        gain, char = max((weight(c, readings) - target_cost[c], c) for c in range(256))
        if gain < best:
            best = gain
            witness = dict(first=sorted(p), second=sorted(x ^ d for x in q),
                           d=d, character=char, gain=gain)
        splits[len(p)-1] += 1
        parity[weight(0xF0, readings)] += 1
        histogram[gain] += 1
        record = (d, tuple(sorted(p)), tuple(sorted(v ^ d for v in q)))
        assert record not in records
        records.add(record)
    encoded = dumps(sorted(records), separators=(',', ':')).encode('ascii')
    result = dict(count=len(records), first_tree_edge_count=dict(splits),
                  odd_entries=dict(parity), max_gain=dict(histogram),
                  minimum=best, example=witness,
                  sha256_sorted_forests=sha256(encoded).hexdigest())
    print(dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
