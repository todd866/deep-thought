"""Check exact discrimination bounds without sampling or floating point."""
from itertools import product
from math import prod
from unittest import TestCase

from atlas.test_slip_order import CONTRAST1, pair_hist


class TrialCount(TestCase):
    def test_one_and_two_trials(self):
        p, q = (sum((pair_hist(1, y, u) for y in range(8)), ()) for u in (1, 0))
        mass = 625*17
        for t in (1, 2):
            rows = [(prod(p[i] for i in w), prod(q[i] for i in w))
                    for w in product(range(64), repeat=t)]
            self.assertEqual(tuple(map(sum, zip(*rows))), (mass**t, mass**t))
            distance = sum(abs(a-b) for a,b in rows)
            self.assertEqual(2*sum(max(a,b) for a,b in rows), 2*mass**t+distance)
            self.assertLessEqual(distance, t*128*mass**(t-1))
            if t == 1:
                self.assertEqual(distance, 128)

    def test_one_changed_trit(self):
        for n in range(1, 5):
            def score(word, first):
                return CONTRAST1[first][word[0]]*prod(CONTRAST1[0][i] for i in word[1:])
            words = list(product(range(8), repeat=n))
            a = sum(abs(score(w,1)) for w in words)
            b = sum(abs(score(w,1)-score(w,0)) for w in words)
            self.assertEqual(8*a*b, 1024**n)

    def test_rounding(self):
        for n, t in [(1,84), (2,766), (5,710544), (10,63108872418)]:
            numerator = 8*625**n*(16**n+1)
            self.assertLess((t-1)*1024**n, numerator)
            self.assertLessEqual(numerator, t*1024**n)
