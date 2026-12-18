import unittest
from collections import Counter
from itertools import product
from atlas.parity_ledger import binary, crossover, delayed, law, verifier
from atlas.reset_ledger import joint


class ParityLedger(unittest.TestCase):
    def test_all_proper_marginals(self):
        for n in range(3, 9):
            for e in (0., .05, .2, .5):
                words = law(n, e)
                for i in range(n):
                    marginal = Counter()
                    for w, mass in words.items():
                        marginal[w[:i]+w[i+1:]] += mass
                    self.assertEqual(len(marginal), 2**(n-1))
                    for mass in marginal.values():
                        self.assertAlmostEqual(mass, 2**(1-n))

    def test_all_partitions(self):
        for n in range(3, 9):
            for e in (0., .05, .1, .2, crossover(), .5):
                words = law(n, e)
                costs = {}
                for labels in product(range(3), repeat=3):
                    update = verifier(n, labels)
                    for w in words:  # includes zero-mass words
                        s = 0
                        for i, x in enumerate(w):
                            s = update(i, s, x)
                        self.assertEqual(s, (sum(w[:-2]) % 2) * w[-2])
                    costs[labels], reset = joint(words, update)
                    self.assertAlmostEqual(reset, binary(.25))
                self.assertAlmostEqual(costs[0, 0, 0], .5)
                self.assertAlmostEqual(costs[0, 1, 1], delayed(e))
                self.assertAlmostEqual(min(costs.values()), min(.5, delayed(e)))

    def test_transition(self):
        self.assertAlmostEqual(delayed(crossover()), .5)
        self.assertLess(delayed(.1), .5)
        self.assertGreater(delayed(.5), .5)
