"""Check the finite ingredients of both uniform nine-entry bounds."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .phase_phrase import profiles
    from .phase_volume import obstruction_tails, forms, carries
else:
    from phase_phrase import profiles
    from phase_volume import obstruction_tails, forms, carries


def costs(nums, denom, n):
    start = [F(v, denom*n) for v in nums]
    rows = [tuple(n*z for z in e) for e, _ in profiles(start, n, 9)]
    return min(map(max, rows)), [min(max(e[:i]+e[i+1:]) for e in rows)
                                 for i in range(9)]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


class Cutoffs(unittest.TestCase):
    def test_minimal_infeasibility(self):
        # Each seed is a bit. Construct its nine entries from scratch.
        words = []
        for seed in product(range(3), repeat=4):
            word = list(seed)
            for _ in range(5):
                word.append(sum(word[-4:]) % 3)
            words.append(word)
        universe = (1 << len(words))-1
        masks = [[sum(1 << j for j, w in enumerate(words) if w[i] == a)
                  for a in range(3)] for i in range(9)]
        found = set()

        def search(i, live, omitted, pattern):
            if i == 9:
                if not live:
                    found.add(pattern)
                return
            if not live:
                return  # omitting the next demand cannot restore a seed
            # Codes 0..2 select a singleton, 3..5 select its complement.
            for code in ((0, 3) if i < 4 else range(6)):
                mask = masks[i][code % 3]
                if code >= 3:
                    mask ^= universe
                shorter = [s & mask for s in omitted]
                if all(shorter):
                    search(i+1, live & mask, shorter+[live], pattern+(code,))

        search(0, universe, [], ())
        expected = {(3,)*4+tuple(a+3 for a in tail)
                    for tail, sphere in obstruction_tails() if sphere}
        self.assertEqual(len(expected), 4)
        self.assertEqual(found, expected)

    def test_short_relation(self):
        w = (-1, 0, 0, -1, 0, -3, -2, 0, 1)
        rows, _ = forms((0,)*5)
        self.assertEqual([dot(w, col) for col in zip(*rows)], [0]*4)
        self.assertEqual(sum(map(abs, w)), 8)
        self.assertEqual(sum(w)%2, 0)
        tails = list(obstruction_tails())
        self.assertEqual(len(tails), 16)
        for tail, _ in tails:
            self.assertNotEqual(dot(w, (0,)*4+tail)%3, 0)

    def test_sphere_relations(self):
        bounds = {
            (0, 0, 1, 1, 0): ((-4, -6, -7, 0, 0, 0, 0, -15, 8), 6, F(1, 20)),
            (1, 0, 0, 0, 1): ((0, 2, 3, 4, 4, 0, 0, -1, 0), 0, F(1, 14)),
        }
        possible = set()
        for tail, sphere in obstruction_tails():
            if sphere:
                for d in carries(tail):
                    if all(abs(a-b) <= 1 for a, b in zip(d, d[1:])):
                        possible.add(min(d, tuple(3-i for i in d)))
        self.assertEqual(possible, set(bounds))
        for d, (w, value, limit) in bounds.items():
            rows, offsets = forms(d)
            self.assertEqual([dot(w, col) for col in zip(*rows)], [0]*4)
            self.assertEqual(-dot(w, offsets), value)
            width = sum(map(abs, w))
            self.assertEqual(F(width-abs(2*value-sum(w)), 2*width), limit)

    def test_extremizers(self):
        for n in (1, 2, 4, 5, 7, 8, 10, 11):
            worst, omit = costs([11, 12, 9, 3], 24, n)
            self.assertEqual(worst, F(11, 24))
            self.assertEqual(omit[2], worst)
            self.assertLess(max(omit[:2]+omit[3:]), F(1, 3))
            self.assertEqual(costs([37, 15, 15, 1], 42, n),
                             (F(5, 14), [F(13, 42)]*9))
            self.assertEqual(costs([0, 0, 1, 1], 2, n),
                             (F(1, 3), [F(1, 6)]+[F(1, 3)]*8))

    def test_collapsed_references(self):
        for n in (3, 6, 9, 12):
            rows = {e for e, _ in profiles([F(1, 2*n), 0, 0, 0], n, 9)}
            self.assertEqual(len(rows), 1)
            self.assertEqual(next(iter(rows))[0], F(1, 2*n))
