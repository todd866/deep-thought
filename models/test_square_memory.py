from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from . import square_memory as model
else:
    import square_memory as model


class MemoryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.a = model.emissions((F(3, 10), F(4, 10)))
        cls.b = model.emissions((F(1, 2), F(0)))

    def test_full_channel_equivalence(self):
        baseline = (317, 48, 88, 27, 101, 24, 16, 19)
        direction = (0, 0, 1, -1, -1, 1, 0, 0)
        for j, word in enumerate(product((0, 1), repeat=3)):
            self.assertEqual(self.a[1][word], F(baseline[j], 640)+F(7*direction[j], 1600))
            self.assertEqual(self.a[-1][word], F(baseline[j], 640)-F(7*direction[j], 1600))
            for s in (-1, 1):
                self.assertEqual((6*self.a[s][word]+self.a[-s][word])/7, self.b[s][word])
        self.assertEqual(model.event_stats(self.a), (F(3, 80), F(7, 1600)))
        self.assertEqual(model.event_stats(self.b), (F(3, 80), F(5, 1600)))

    def test_markov_inversion(self):
        for dist in (self.a, self.b):
            mu, amplitude = model.event_stats(dist)
            for rho in (F(-1), F(-2, 5), F(1, 7), F(1)):
                cov = [F(0), F(0)]
                for s,t,u in product((-1, 1), repeat=3):
                    prob = (1+rho*s*t)*(1+rho*t*u)/8
                    for k,last in enumerate((t,u)):
                        cov[k] += prob*(dist[s][1,0,1]-mu)*(dist[last][1,0,1]-mu)
                self.assertEqual(model.markov_recover(*cov), (rho, amplitude**2))
        with self.assertRaises(ValueError):
            model.markov_recover(0, 0)

    def test_pair_without_assumptions_on_persistence(self):
        for dist in (self.a, self.b):
            mu, a = model.event_stats(dist)
            for bias in (F(0), F(1, 7), F(1, 2), F(1)):
                single, both = model.paired_event(dist, bias)
                self.assertEqual(both-2*mu*single+mu**2, a*a)

    def test_reconstruct_unordered_squares(self):
        for x, y in product((F(0), F(1, 5), F(1, 2), F(59, 100)), repeat=2):
            dist = model.emissions((x, y))
            for bias in (F(0), F(2, 7), F(1)):
                single, both = model.paired_event(dist, bias)
                triple = bias*dist[1][1,1,1]+(1-bias)*dist[-1][1,1,1]
                self.assertEqual(model.paired_moments(single, both, triple),
                                 (1, -x*x-y*y, x*x*y*y))

    def test_private_flips_only_work_when_independent_across_banks(self):
        mu, a = model.event_stats(self.a)
        _, b = model.event_stats(self.b)
        self.assertEqual((6*a/7-a/7)**2, b*b)
        self.assertEqual(a*a-b*b, F(3, 320000))
