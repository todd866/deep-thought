"""Small exhaustive checks and deterministic stratified phase quadrature."""
from collections import Counter
from itertools import combinations, product
from math import fsum, pi, prod, sqrt
from unittest import TestCase
from atlas.test_pair_transfer import shift


def tables(k):
    m = 8**k
    for rows in product(range(m), repeat=k):
        yield tuple(sum(((x & row).bit_count() % 2) << i
                        for i, row in enumerate(rows)) for x in range(m))


def conditional_variance(q, n=128):
    # Divide by r^2 before summing. Each bin has the same multiplicity.
    d = 1/(32*sqrt(q**3))
    def one(j):
        xs = [2*pi*(j+(i+.5)/n)/q for i in range(n)]
        vals = [(shift(x+d)-shift(x))/(2*d) for x in xs]
        mu = fsum(vals)/n
        return mu, fsum((v-mu)**2 for v in vals)/n
    means,vs = zip(*(one(j) for j in range(q)))
    return fsum(means)/q, fsum(vs)/q


class TripleEcho(TestCase):
    def test_every_triple(self):
        maps = [tuple(b ^ v for v in row) for row in tables(1) for b in (0,1)]
        for js in combinations(range(8),3):
            counts = Counter(tuple(row[j] for j in js) for row in maps)
            self.assertEqual(counts,Counter({v:2 for v in product(range(2),repeat=3)}))
        self.assertTrue(all(row[0]^row[1]^row[2]^row[3] == 0 for row in maps))

    def test_full_rank_fibres(self):
        for k in (1,2):
            m,q = 8**k,2**k
            good = 0
            for row in tables(k):
                counts = Counter(row)
                if len(counts) == q:
                    good += 1
                    self.assertEqual(set(counts.values()),{m//q})
            self.assertEqual(good,prod(m-2**j for j in range(k)))
            self.assertLessEqual(m*(m**k-good),(q-1)*m**k)

    def test_conditional_variance(self):
        for q in (4,8,16,32,64,128,256):
            mean,var = conditional_variance(q)
            self.assertAlmostEqual(mean,0,delta=1e-9)
            self.assertLess(var,49*pi*pi/(12*q*q))
            self.assertLess(var,.4)

    def test_four_wise_parity(self):
        # Five signs with product one. Every four are independent.
        rows = [r+(prod(r),) for r in product((-1,1),repeat=4)]
        for js in combinations(range(5),4):
            self.assertEqual(len({tuple(row[j] for j in js) for row in rows}),16)
        for power in (2,4):
            def moment(xs):
                return sum(sum(r)**power for r in xs)/len(xs)
            self.assertEqual(moment(rows),moment(list(product((-1,1),repeat=5))))

    def test_strict_separation_with_smoothing(self):
        from fractions import Fraction as F
        q = 1024
        # pi^2 < 10, exp(-1/256) >= 255/256.
        upper = (F(1,2)+F(49,32)*(F(10,3)+1))/q**2
        lower = F(255,256)/(8192*10)
        self.assertLess(upper,F(7,10**6))
        self.assertGreater(lower,F(12,10**6))
