from fractions import Fraction as F
from itertools import combinations, product
from unittest import TestCase
from atlas.dyadic_cycle import fit_period, limiting_error
from atlas.test_dyadic_record import bit


def words(p):
    for s in combinations(range(p),p//3):
        yield [int(i in s) for i in range(p)]


class NoisyCycle(TestCase):
    def test_direct_fit(self):
        for p in (3,6,9):
            pool = list(words(p))
            for bits in product((0,1,None),repeat=5):
                def cost(w):
                    return sum(b != w[i%p] for i,b in enumerate(bits) if b is not None)
                e,w = fit_period(bits,p)
                self.assertEqual(sum(w),p//3)
                self.assertEqual(e,cost(w))
                self.assertEqual(e,min(map(cost,pool)))

    def test_one_miss(self):
        for k in range(7):
            q = 2**k
            bits = [bit(i) for i in range(1,5*q+1)]
            for p in range(3,3*q,3):
                self.assertGreaterEqual(fit_period(bits,p)[0],2)
            self.assertEqual(fit_period(bits,3*q)[0],1)
            bits[-1] = None
            self.assertEqual(fit_period(bits,3*q)[0],0)

    def test_density(self):
        for p in (3,6,9,12,15):
            q = p & -p
            freq = [F(1+bit(q),3) if i%q==0 else F(bit(i)) for i in range(1,p+1)]
            def cost(w):
                return sum(1-x if b else x for b,x in zip(w,freq))/p
            self.assertEqual(min(map(cost,words(p))),F(4,9*q))
            best = min(F(4,9*(j & -j)) for j in range(3,p+1,3))
            self.assertEqual(limiting_error(p),best)

    def test_long_prefix(self):
        for k in range(6):
            q = 1<<k
            n = 3*q*4096
            e,_ = fit_period((bit(i) for i in range(1,n+1)),3*q)
            self.assertLessEqual(abs(e-n*limiting_error(3*q)),4)
