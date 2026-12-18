from fractions import Fraction as F
import unittest
from atlas.parity_envelope import binary, exact_sign, excess, matching_noise, slope4, zero
from atlas.parity_feedback import bits, partitions, ratio
from atlas.parity_ledger import delayed


class Envelope(unittest.TestCase):
    def test_bracket(self):
        self.assertEqual(exact_sign(F(131, 1000), F(3, 4)), -1)
        self.assertEqual(exact_sign(F(132, 1000), F(3, 4)), 1)
        e = matching_noise()
        self.assertAlmostEqual(e, .13163461833)
        self.assertAlmostEqual(excess(e, .75), .32777173455)
        self.assertLess(delayed(e), .5)

    def test_derivative_and_minimum(self):
        for e in (.05, matching_noise(), .2, .4):
            r = zero(lambda x: slope4(e, x), .00001, .99999)
            for i in range(101):
                self.assertLessEqual(excess(e, r), excess(e, i/100)+1e-12)
            for x in (.1, .35, .75, .91):
                diff = (excess(e, x+1e-6)-excess(e, x-1e-6))/2e-6
                self.assertAlmostEqual(slope4(e, x), 4*diff, places=7)
            self.assertAlmostEqual(excess(e, 1), delayed(e))

    def test_bound_against_all_binary_seed_partitions(self):
        r = zero(lambda x: slope4(.2, x), .5, .8)
        floor = binary(.25)+excess(.2, r)
        for k in range(1, 10):
            weights = (10-k, k)
            for labels in partitions(6):
                charge = bits(weights, ratio(weights, labels))+binary(.25)-binary(k/10)
                self.assertGreaterEqual(charge+1e-12, floor)
