from fractions import Fraction as F
from itertools import product
import unittest
from atlas.noisy_run import certificate, correct, masses


class NoisyRun(unittest.TestCase):
    def test_raw_bits(self):
        for m, copies in [(2, 4), (3, 3), (5, 2)]:
            p = F(1, 4)
            results = [F(0)]*m
            for x in product(range(2), repeat=m*copies):
                errors = sum(bit != int(i % m != 0) for i, bit in enumerate(x))
                counts = [sum(x[j::m]) for j in range(m)]
                winners = [i for i, c in enumerate(counts) if c == min(counts)]
                for i in winners:
                    results[i] += p**errors*(1-p)**(len(x)-errors)/len(winners)
            d = correct(m, copies, p)
            self.assertEqual(results, [d]+[(1-d)/(m-1)]*(m-1))

    def test_adaptive(self):
        def tail(history, high, k):
            if len(history) == 6:
                return int(sum(history) >= k)
            p = F(1+sum(history), 24)
            if high:
                p = 1-p
            return (1-p)*tail(history+[0], high, k)+p*tail(history+[1], high, k)
        for k in range(7):
            self.assertGreaterEqual(tail([], True, k), sum(masses(6, F(3,4))[k:]))
            self.assertLessEqual(tail([], False, k), sum(masses(6, F(1,4))[k:]))

    def test_certificates(self):
        for p, c, bits, k, floor in [(F(1,10),3,960,6,96768),
                                     (F(1,4),9,2760,6,93155),
                                     (F(2,5),55,16560,5,88129)]:
            length, threshold, gap = certificate(5, 4, c, p, 10)
            self.assertEqual((length, threshold, int(100000*gap)), (bits, k, floor))

    def test_endpoints(self):
        for m in range(2, 8):
            self.assertEqual(certificate(m, m-1, 2, F(1,2), 5)[2], 0)
            self.assertEqual(certificate(m, m-1, 2, 0, 5)[2], 1-F(1,4)**5)
            self.assertEqual(certificate(m, m, 2, 0, 5)[2], 0)
