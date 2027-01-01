"""Finite check for a two-root model of one correction in stripe 2.

Hypotheses of the model
* Two endpoints of each output (1, 2, 4, 8) are split among an early
  component, a later component, and all other components. The early and
  later components have the same total signature r. The others have total
  zero. Their actual number and internal connectivity are unrestricted.
* Within a component signatures arise from the endpoint names by merging
  two tokens with XOR. Tokens may remain unmerged. A signature of zero is
  always available. We allow an observed signature to be used arbitrarily
  many times, including at distinct input coordinates.
* The four stripe-1 and four stripe-2 input coordinates each contribute one
  direct signature. At a displaced coordinate it is the required column
  XOR r, and must occur outside the later component. At every other
  coordinate it is the required column itself and can be anywhere.

The third group lets disconnected trees supply direct signatures even at
displaced coordinates. We even allow these trees to merge with one another.
All partial merge histories are included, so a palette need not contain
the total of its group. Zero tokens can be dropped because merging one
into another token never creates a new signature.

This tests necessary conditions in the stated abstract model only. In
particular it does not show that actual circuits satisfy the hypotheses,
or that surviving assignments can be realized by circuits. It says
nothing about coincident wires without additional constraints on the
other labels. Counts of states refer to distinct tuples of groups,
palettes and displacement masks, not counts of circuits or merge orders.

Uses Python 3.11 or newer. Run without -O to enable all assertions.
"""

from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import xor

NAMES = (1, 2, 4, 8)
# The low four bits of a displacement mask refer to the four stripe-1
# coordinates, the high four bits to stripe 2. Byte order is 0, 1, 2, 3.
COLUMNS = (9, 3, 6, 12, 14, 13, 11, 7)


def tokens(counts):
    return tuple(v for v, n in zip(NAMES, counts) for _ in range(n))


def groups():
    # For each name independently distribute its two identical copies.
    splits = [(i, j, 2-i-j) for i in range(3) for j in range(3-i)]
    for assignment in product(splits, repeat=4):
        early, late, other = map(tokens, zip(*assignment))
        r = reduce(xor, early, 0)
        if reduce(xor, late, 0) == r:
            assert reduce(xor, other, 0) == 0
            yield r, early, late, other


@lru_cache(None)
def palettes(xs):
    # Bit s records that the signature s has appeared. Stopping now,
    # including before the first merge, is always permitted.
    initial = 1 | sum(1 << x for x in set(xs))
    seen = {initial}
    for i, j in combinations(range(len(xs)), 2):
        value = xs[i] ^ xs[j]
        rest = [x for k, x in enumerate(xs) if k != i and k != j]
        if value:
            rest.append(value)
        seen.update(initial | p for p in palettes(tuple(sorted(rest))))
    return seen


def contains(palette, signature):
    return bool(palette & (1 << signature))


def surviving_masks(r, early, late, other):
    # More than one choice can be legal at the same coordinate.
    options = []
    for x in COLUMNS:
        shifts = []
        if contains(early | late | other, x):
            shifts.append(0)
        if contains(early | other, x ^ r):
            shifts.append(1)
        if not shifts:
            return
        options.append(shifts)
    for bits in product(*options):
        yield sum(b << i for i, b in enumerate(bits))


def weights(mask):
    return (mask & 15).bit_count(), (mask >> 4).bit_count()


def check():
    counts = Counter()
    masks = {r: set() for r in (5, 10, 15)}
    tested = 0
    for r, early, late, other in groups():
        for e, l, o in product(palettes(early), palettes(late), palettes(other)):
            tested += 1
            for m in surviving_masks(r, e, l, o):
                assert r in masks
                counts[r] += 1
                masks[r].add(m)
                assert not other
                assert late == tuple(x for x in NAMES if x & r)
                assert early == tokens([1 if x & r else 2 for x in NAMES])

                # Which direct signatures can occur in each component?
                can_late = set()
                must_late = set()
                for i, x in enumerate(COLUMNS):
                    if m & (1 << i):
                        assert contains(e, x ^ r)
                        continue
                    if contains(l, x):
                        can_late.add(x)
                    if not contains(e, x):
                        must_late.add(x)
                assert must_late == can_late
                if r == 15:
                    assert can_late in ({3, 12}, {9, 6})
                    assert (m & 15) in (0, 1, 2, 4, 8, 5, 10)
                else:
                    assert not can_late

    assert tested == 25410
    assert counts == {5: 176, 10: 176, 15: 104}
    assert {r: len(ms) for r, ms in masks.items()} == {5: 26, 10: 26, 15: 15}
    assert masks[15] == {0x71, 0x78, 0xb4, 0xb8, 0xd2, 0xd4, 0xe1, 0xe2,
                         0xf0, 0xf1, 0xf2, 0xf4, 0xf5, 0xf8, 0xfa}
    for r in (5, 10):
        assert set(map(weights, masks[r])) == {(2, 2), (2, 3), (2, 4), (1, 3), (3, 3)}
    assert set(map(weights, masks[15])) == {(0, 4), (1, 3), (1, 4), (2, 4)}
    print(f"Group and palette combinations checked: {tested}")
    for r, ms in masks.items():
        print(f"r={r}, states={counts[r]}, masks={len(ms)}, weights={sorted(set(map(weights, ms)))}")
        print(" ".join(f"{m:02x}" for m in sorted(ms)))


if __name__ == "__main__":
    check()
