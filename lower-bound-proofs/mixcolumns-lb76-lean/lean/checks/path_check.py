"""Cross-check the two-root finite experiment by assembling four paths.

The two methods share a statement of the finite problem and a canonical
record format. This file does not import the Prüfer enumerator. The Prüfer
calculation allows arbitrary crossing signatures. Here we only need to
search signatures 5, 10 and 15 to reproduce its entire set of records.
"""
from collections import Counter
from functools import reduce
from hashlib import sha256
from itertools import permutations
import json
from operator import or_
from pathlib import Path

from span import STRIPE, aes_rows


def pack(x):
    """Low nibble is stripe 1. High nibble is stripe 2."""
    positions = [8 * i + t for t in (1, 2) for i in range(4)]
    return sum(((x >> j) & 1) << i for i, j in enumerate(positions))


rows = list(aes_rows())
demands = [pack(r) for r in rows[2::8]]
visible = [pack(r) for r in rows if r & (STRIPE[0] | STRIPE[3] | STRIPE[7])]
assert demands == [0xE3, 0xD6, 0xBC, 0x79]


def extend(vertex, start, labels):
    return tuple((start + j - 1 if j else vertex, start + j, label)
                 for j, label in enumerate(labels))


def trees(paths, edges=(), seen=0):
    """Label 8 is an artificial edge joining the two roots.

    The path intersection graph is checked to stay connected in this
    ordering. In a tree the intersection with the current subtree must
    be a single path. New edges may extend either end, in any order.
    """
    if not paths:
        assert seen == 511 and len(edges) == 9
        yield edges
        return
    path = min(paths, key=lambda y: (not (y & seen), (y & ~seen).bit_count(), y))
    shared = path & seen
    n = len(edges) + 1
    if edges:
        assert shared
        degree = Counter(x for a, b, i in edges if shared >> i & 1 for x in (a, b))
        if len(degree) != shared.bit_count() + 1 or max(degree.values()) > 2:
            return
        a, b = (x for x in degree if degree[x] == 1)
    else:
        a = b = 0
    labels = [i for i in range(9) if (path & ~seen) >> i & 1]
    for seq in permutations(labels):
        if not edges and seq[0] > seq[-1]:
            continue  # reverse of the same initial path
        for k in (range(len(seq) + 1) if edges else [0]):
            new = extend(a, n, seq[:k]) + extend(b, n + k, seq[k:])
            yield from trees(paths - {path}, edges + new, seen | path)


def models():
    for crossing in (5, 10, 15):
        for d in range(1, 256):
            paths = {v ^ ((256 | d) if crossing >> i & 1 else 0)
                     for i, v in enumerate(demands)}
            assert len(paths) == 4 and 0 not in paths and reduce(or_, paths) == 511
            for tree in trees(paths):
                (u, v), = [(x, y) for x, y, i in tree if i == 8]
                adj = [[] for _ in range(10)]
                for x, y, i in tree:
                    if i != 8:
                        adj[x].append((y, i))
                        adj[y].append((x, i))

                def walk(x, parent, value):
                    yield value
                    for z, i in adj[x]:
                        if z != parent:
                            yield from walk(z, x, value ^ (1 << i))

                for x, y in ((u, v), (v, u)):
                    first = tuple(sorted(walk(x, -1, 0)))
                    second = tuple(sorted(walk(y, -1, d)))
                    if any((z ^ d) & d for z in second):
                        continue  # d can only use labels from the first component
                    yield (d, first, second)


def weight(words, c):
    return sum((v & c).bit_count() & 1 for v in words)


def check():
    reference = json.loads(Path(__file__).with_name('prufer.json').read_text())
    records = set(models())
    encoded = json.dumps(sorted(records), separators=(',', ':')).encode('ascii')
    digest = sha256(encoded).hexdigest()
    assert digest == reference['sha256_sorted_forests']
    assert len(records) == reference['count']
    costs = [weight(visible, c) for c in range(256)]
    gain, odd, splits = Counter(), Counter(), Counter()
    for d, first, second in records:
        vertices = set(first + second)
        assert all(any(x ^ y in vertices for x in vertices) for y in demands)
        # Remove occurrences of roots, even if one value occurs on both sides.
        readings = first[1:] + tuple(x for x in second if x != d)
        assert len(readings) == 8
        gain[max(weight(readings, c) - costs[c] for c in range(256))] += 1
        odd[weight(readings, 0xF0)] += 1
        splits[len(first) - 1] += 1
    for name, table in [('max_gain', gain), ('odd_entries', odd),
                        ('first_tree_edge_count', splits)]:
        assert {str(k): v for k, v in table.items()} == reference[name]
    assert min(gain) == reference['minimum'] == 4
    print('Matched', len(records), 'forests. Minimum gain', min(gain), 'SHA256', digest)


if __name__ == '__main__':
    check()
