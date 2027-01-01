"""Independent finite cross-checks for the projected helper arguments.

Run with Python 3.10 or newer. These are diagnostics. The Lean proof does not
import these results. Nibbles are packed as (height << 4) | low.
"""
from itertools import combinations
import json

UNITS = {1, 2, 4, 8}
GOALS = {0x33, 0x66, 0xCC, 0x99, 0x3E, 0x6D, 0xCB, 0x97}
BASE = UNITS | set(range(0, 256, 16))
ANCHORS = BASE | GOALS
FREE = sorted(set(range(256)) - ANCHORS)


def span(values):
    result = {0}
    for value in values:
        result |= {value ^ x for x in result}
    return frozenset(result)


def build(helpers, space, initial):
    # Each pure XOR is allowed. Mixed values may hand back any available
    # low label, with the high nibble chosen freely.
    have = set(BASE)
    while True:
        if initial:
            permits = span({t & 15 for t in have} & space)
        else:
            permits = space
        added = {t for t in (GOALS | helpers) - have
                 if (t & 15) in permits or any((t ^ x) in have for x in have)}
        if not added:
            return GOALS <= have
        have |= added


def two_helpers():
    spaces = {span(v) for v in combinations(range(1, 16), 3)}
    spaces = sorted((s for s in spaces if len(s) == 8), key=lambda s: sorted(s))
    counts = []
    for space in spaces:
        # The first time a target outside the space is obtained, at least
        # one parent must be a helper. No two nonzero anchors can produce it.
        outside = {t for t in GOALS if (t & 15) not in space}
        loose = ordered = 0
        for a, b in combinations(FREE, 2):
            helpers = {a, b}
            pool = ANCHORS | helpers
            if any((t ^ a) not in pool and (t ^ b) not in pool for t in outside):
                continue
            if build(helpers, space, initial=False):
                loose += 1
                ordered += int(build(helpers, space, initial=True))
        counts.append((loose, ordered))
    assert len(spaces) == 15
    assert counts.count((5, 0)) == 4 and counts.count((0, 0)) == 11
    return dict(hyperplanes=len(spaces), unordered_helper_pairs=len(FREE)*(len(FREE)-1)//2,
                loose_survivors=sum(x for x, _ in counts),
                chronological_survivors=sum(y for _, y in counts))


def one_helper():
    needs = {frozenset(t & 15 for t in UNITS | GOALS if t ^ x not in ANCHORS)
             for x in FREE}
    assert min(map(len, needs)) == 8
    for size in (3, 4):
        least = 12
        for labels in combinations(range(1, 16), size):
            scored = set(labels) | {a ^ b for a, b in combinations(labels, 2)}
            least = min(least, min(len(w - scored) for w in needs))
        assert least == (4 if size == 3 else 1)
    return dict(different_required_sets=len(needs), missed_by_three=4, missed_by_four=1)


def collisions():
    # If only r duplicates can be distributed across fixed low pairs,
    # compute the maximum number of opposite-parity pairs.
    best = [0]
    for r in range(1, 6):
        best.append(max(best[r-k] + (k+1)**2//4 for k in range(1, r+1)))
    assert best == [0, 1, 2, 4, 6, 9]
    return best


def main():
    assert all(a ^ b not in GOALS for a, b in combinations(ANCHORS - {0}, 2))
    assert span({3, 6, 12}) == {x for x in range(16) if x.bit_count() % 2 == 0}
    result = dict(two_helper_test=two_helpers(), one_helper_test=one_helper(),
                  max_odd_pairs_by_repeats=collisions())
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
