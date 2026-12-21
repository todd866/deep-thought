"""Enumerate all time-dependent reversible tag dynamics on short block histories."""
from itertools import permutations, product
from unittest import TestCase


class TestClock(TestCase):
    def test_decoder(self):
        for N in range(41):
            m = N//2+1
            for age in range(N+1):
                for ticks in range(age,2*age+1):
                    low = (ticks+1)//2
                    self.assertEqual(low+(age-low)%m,age)
                    for e in range(N//2+1):
                        k = (age-low)//(2*e+1)
                        self.assertLess(k,N//2//(2*e+1)+1)
                        self.assertLessEqual(abs(low+k*(2*e+1)+e-age),e)

    def test_permutation_bound(self):
        for m,depth in ((1,6),(2,5),(3,3)):
            perms = list(permutations(range(m)))
            for schedule in product(product(perms,repeat=2),repeat=depth):
                spans = {0:(0,0)}
                for n,(short,long) in enumerate(schedule,1):
                    new = {}
                    for c,(lo,hi) in spans.items():
                        for d,step in ((short[c],1),(long[c],2)):
                            a,b = new.get(d,(2*n+1,0))
                            new[d] = min(a,lo+step),max(b,hi+step)
                    spans = new
                    for lo,hi in spans.values():
                        self.assertGreaterEqual(hi+len(spans),2*n+1)
                    e = max((hi-lo+1)//2 for lo,hi in spans.values())
                    self.assertGreaterEqual(m+2*e,n+1)

    def test_example(self):
        self.assertEqual(100//11+1,10)
        self.assertEqual(100+1-2*5,91)
