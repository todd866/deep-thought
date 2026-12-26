from fractions import Fraction as F
from itertools import product
import unittest
from atlas.noisy_direction import budget,error


class NoisyDirection(unittest.TestCase):
    def test_all_words(self):
        for q in [F(0), F(1,4), F(1,3), F(2,5), F(1,2)]:
            for n in range(1,7):
                def row(x):
                    return [q**d*(1-q)**(n-d)
                            for d in ((x^y).bit_count() for y in range(1<<n))]
                zero = row(0)
                # Bit symmetry makes each pair a translate of a pair starting at zero.
                best = max(sum(abs(u-v) for u,v in zip(zero,row(x)))/2
                           for x in range(1<<n))
                self.assertEqual(best,1-2*error(n,q))

    def test_threshold(self):
        for q in (F(0),F(1,4),F(1,3),F(7,20),F(2,5),F(9,20),F(49,100)):
            n,extra = budget(q)
            self.assertGreater(error(n-1,q),F(1,3))
            p = error(n,q)
            self.assertEqual(p+(1-2*p)*extra,F(1,3))
            self.assertTrue(0<=extra<=F(1,2))
        self.assertEqual(budget(F(1,3)),(1,0))
        self.assertIsNone(budget(F(1,2)))
        with self.assertRaises(OverflowError):
            budget(F(2,5),1)

    def test_correction_on_paths(self):
        q = F(2,5)
        n,extra = budget(q)
        p = error(n,q)
        for directions in product((0,1),repeat=5):
            prob = F(1,2)
            r = 0
            for a,b in zip(directions,directions[1:]):
                r += a!=b
                prob *= sum((p if a!=z else 1-p)*(extra if b!=z else 1-extra)
                            for z in (0,1))
            self.assertEqual(prob*2**r,F(1,2)*F(2,3)**4)
