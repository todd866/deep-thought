"""Exact certificate over all stationary sliding three-bit truth tables."""
from itertools import product
from unittest import TestCase, main


def clip(mask, w):
    return tuple((mask >> (4*a+2*b+c)) & 1 for a,b,c in zip(w,w[1:],w[2:]))


def coefficients(mask):
    # Coefficients of p^k q^(6-k) in P(1101)-P(1011).
    d = [0]*7
    for w in product((0,1), repeat=6):
        y = clip(mask, w)
        d[sum(w)] += (y == (1,1,0,1)) - (y == (1,0,1,1))
    return d


def dominates(upper, lower):
    # Exact sufficient certificate in basis (1-t)^2, t(1-t), t^2 on [0,1].
    a,b,c = (x-y for x,y in zip(upper, lower))
    return min(a, 2*a+b, a+b+c) >= 0


def distance(counts):
    return sum(abs(n-counts[w[::-1]]) for w,n in counts.items())//2


class Rules(TestCase):
    def test_envelope(self):
        first, second = [1,1,-1], [0,2,0]
        self.assertEqual(coefficients(78), [0,0,*first,0,0])
        self.assertEqual(coefficients(29), [0,0,*second,0,0])
        for mask in range(256):
            d = coefficients(mask)
            self.assertEqual(d[:2]+d[5:], [0]*4)
            for sign in (1,-1):
                poly = [x*sign for x in d[2:5]]
                self.assertTrue(any(dominates(u,poly) for u in (first,second)), mask)

    def test_channel(self):
        words = list(product((0,1), repeat=4))
        best = []
        for mask in range(256):
            raw = dict.fromkeys(words,0)
            for w in product((0,1), repeat=6):
                raw[clip(mask,w)] += 3**w.count(0)
            best.append(distance(raw))
            for lo,hi in [(1,9),(2,7),(4,4),(9,1)]:
                noisy = raw.copy()
                for i in range(4):
                    new = dict.fromkeys(words,0)
                    for w,n in noisy.items():
                        t = hi if w[i] else lo
                        for y,weight in enumerate((10-t,t)):
                            new[w[:i]+(y,)+w[i+1:]] += weight*n
                    noisy = new
                self.assertEqual(distance(noisy), 10*abs(hi-lo)**3*distance(raw))
        self.assertEqual(max(best),396)
        self.assertEqual([i for i,x in enumerate(best) if x==396],[78,92,163,177])


if __name__ == '__main__':
    main()
