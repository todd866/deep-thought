import unittest
from math import comb
from atlas.parity_learning import costs, train_step
from atlas.parity_ledger import crossover, delayed


class Learning(unittest.TestCase):
    def test_counter_and_charge(self):
        for e in (0., .01, .1, crossover(), .25, .5):
            counts = [1.]
            for m in range(1, 17):
                counts, loss = train_step(counts, e)
                self.assertGreaterEqual(loss, -1e-12)
                self.assertLessEqual(loss, delayed(e)+1e-12)
                for k, prob in enumerate(counts):
                    self.assertAlmostEqual(prob, comb(m,k)*e**k*(1-e)**(m-k))

    def test_budget(self):
        for m in (1, 5, 20):
            for k in range(51):
                total, benchmark, bound = costs(200, m, k/100)
                self.assertGreaterEqual(total+1e-10, benchmark)
                self.assertLessEqual(total-benchmark, bound+1e-10)

    def test_noiseless(self):
        total, benchmark, _ = costs(1000, 20, 0.)
        self.assertAlmostEqual(total, benchmark)
