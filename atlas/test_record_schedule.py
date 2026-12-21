"""Construct the minimal periodic writer from its output cycles."""
import unittest
from collections import Counter
from itertools import combinations_with_replacement, product


def build(lengths, m, check_futures=True):
    zero = (0,) * len(lengths)
    cycles = []
    seen = set()
    counts = Counter()
    for a in product(range(m), repeat=len(lengths)):
        word = [a]
        if a != zero:
            for t in range(1, max(lengths)+1):
                word.append(tuple(v if t > end else 0 for v, end in zip(a, lengths)))
        if check_futures:
            for t in range(len(word)):
                future = tuple(word[t:] + word[:t])
                assert future not in seen
                seen.add(future)
        cycles.append(word)
        counts.update(word)
    width = max(counts.values())
    next_slot = Counter()
    perm = {(a, j): (a, j) for a in counts for j in range(width)}
    for word in cycles:
        path = [(word[0], 0)]
        for a in word[1:]:
            next_slot[a] += 1
            path.append((a, next_slot[a]))
        perm.update(zip(path, path[1:]+path[:1]))
    assert set(perm) == set(perm.values())
    for word in cycles:
        x = (word[0], 0)
        for a in word:
            assert x[0] == a
            x = perm[x]
        assert x == (word[0], 0)
    return counts


class Schedule(unittest.TestCase):
    def test_heterogeneous(self):
        for m, n in product((2, 3), range(1, 5)):
            for lengths in combinations_with_replacement(range(1, 7), n):
                counts = build(lengths, m)
                s, d = min(lengths), max(lengths)
                tail = sum(m**sum(v >= t for v in lengths)-1 for t in range(s+1, d+1))
                zero = counts.pop((0,)*n)
                self.assertEqual(zero, 1 + (m**n-1)*s + tail)
                self.assertEqual(max(counts.values()), 1+d-s+tail)
                self.assertEqual(zero < max(counts.values()), m**n*s < d)

    def test_two_bits(self):
        for s, expected in ((1, 2047), (256, 1537), (512, 2049), (1024, 3073)):
            counts = build((s, 1024), 2, False)
            self.assertEqual(max(counts.values()), expected)
            self.assertEqual(expected, 1537 + 2*abs(s-256))
