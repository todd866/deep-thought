"""Count reachable registers under reversible updates, with the depth supplied."""
from math import comb
from itertools import product
from unittest import TestCase
from atlas.test_selector_reuse import pair


def advance(h, symbol, modulus):
    return tuple((v+(i == symbol)) % modulus for i, v in enumerate(h))


def decide(h,n):
    # Counts of decisive, 3/2, 3/4, 5/4, 7/6. Remaining entries have odds 1/2.
    z,b,c,d,e = h
    a = n-sum(h)
    return z > 0 or 3**(b+c)*5**d*7**e > 2**(a+b+2*c+2*d)*6**e


class TestRetention(TestCase):
    def test_histograms(self):
        for k,N in [(2,50),(5,12)]:
            states = {(0,)*k}
            for n in range(1,N+1):
                moved = [{advance(h,i,N+1) for h in states} for i in range(k+1)]
                self.assertTrue(all(len(m) == len(states) for m in moved))
                new = set.union(*moved)
                self.assertEqual(len(new),comb(n+k,k))
                self.assertEqual(moved[0],{h for h in new if h[0]})
                self.assertEqual(len(new-moved[0]),comb(n+k-1,k-1))
                states = new

    def test_decisions(self):
        ab = pair(1)
        labels = (0,5,1,2,5,3,2,4)
        for n in range(1,6):
            for seq in product(range(8),repeat=n):
                h,a,b = (0,)*5,1,1
                for i in seq:
                    h = advance(h,labels[i],n+1)
                    a,b = a*ab[i][0],b*ab[i][1]
                self.assertEqual(decide(h,n),a>b)

    def test_trigger_never_forgets(self):
        for n in range(1,21):
            histories = {(n-i,i) for i in range(n+1)}
            for _ in range(10):
                histories = {advance(h,0,n+11) for h in histories}
                self.assertEqual(len(histories),n+1)
                self.assertTrue(all(z>0 for z,_ in histories))
