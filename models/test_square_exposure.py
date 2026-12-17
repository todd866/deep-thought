from fractions import Fraction as F
from itertools import combinations
from math import comb
from unittest import TestCase

from models.square_exposure import strings,min_prefix,shift_bound,delay_bound
from models.square_spectrum import certify
from models.square_tuning import tapered,sqrt_lower


class ExposureTest(TestCase):
    def test_embedding(self):
        axes = strings(27)
        self.assertEqual(len(axes),55)
        self.assertEqual(max(max(a) for a in axes),27)
        self.assertEqual({len(a) for a in axes},{4})
        for a,b in combinations(axes,2):
            self.assertEqual(sum(a[i]!=b[i] for i in a.keys() & b.keys())%2,1)

    def test_prefix(self):
        # Exhaust full ternary tree length profiles through nine internal nodes.
        profiles = {(0,)}
        for _ in range(9):
            profiles = {tuple(sorted(p[:j]+p[j+1:]+(v+1,)*3))
                        for p in profiles for j,v in enumerate(p)}
            size = len(next(iter(profiles)))
            for k in (size-1,size):
                self.assertEqual(min(sum(p[:k]) for p in profiles),min_prefix(k))

    def test_hypergeometric(self):
        for n in range(1,15):
            weights = [F(comb(n,k)**2,comb(2*n,n)) for k in range(n+1)]
            self.assertEqual(sum(w*(k+1)**2 for k,w in enumerate(weights)),
                             (F(n,2)+1)**2+F(n*n,4*(2*n-1)))
            axes = strings((n+2)//2)
            exact = sum(w*F(9,10)**(2*(k+1)*len(axes[0])) for k,w in enumerate(weights))
            for cut in range(1,n+2):
                self.assertLessEqual(exact,shift_bound(n,cut,10))

    def test_reversal(self):
        low = delay_bound(sqrt_lower(certify(4096,tapered())),4096,4,10**6)
        high_squared = shift_bound(4096,1970,10**6)
        self.assertGreater(low,F(9909,10000))
        self.assertLess(high_squared,F(9865,10000)**2)
