import unittest
from fractions import Fraction as F
from itertools import product
from atlas.record_rank import margin, test_record as evaluate, sample
from atlas.reset_run import pair


class RecordRank(unittest.TestCase):
    def test_two_by_two(self):
        for a,b,c,d in product(range(-2,3), repeat=4):
            self.assertEqual(margin([[a,b],[c,d]]),
                             F(abs(a*d-b*c), sum(map(abs,(a,b,c,d))) or 1))

    def test_population(self):
        for m in range(2,8):
            q, p = F(4,5), F(1,10)
            c = 1-2*p
            mu = p+c/m
            ix = range(m-1)
            cov = [[pair(m,q,p,m+i-j)-mu**2 for j in ix] for i in ix]
            expected = c*c*q**m/m/(m-1+sum(q**i for i in ix)*sum(q**(-i) for i in ix))
            self.assertEqual(margin(cov), expected)

    def test_record_indices(self):
        for bits in product(range(2), repeat=8):
            self.assertEqual(evaluate(bits,2)[0], F(abs((bits[1]-bits[5])*(bits[3]-bits[7])),4))
        self.assertEqual(evaluate([0]*100,5), (0,1))
        self.assertEqual(evaluate([0,1,1,1,1]*100,5), (0,1))
        with self.assertRaises(ValueError):
            evaluate([2]*10,5)

    def test_fixed_design(self):
        for m in (4,5):
            data = sample(m,250000*5//m,731)
            g, p = evaluate(data,5)
            if m == 4:
                self.assertEqual(p,1)
            else:
                self.assertGreater(g,F(63,10000))
                self.assertLess(p,F(8,10**8))
