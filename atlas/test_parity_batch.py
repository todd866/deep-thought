from fractions import Fraction as F
from itertools import product
import unittest
from atlas.parity_batch import audit, distribution, overhead, tape
from atlas.parity_envelope import binary, excess
from atlas.parity_ledger import law
from atlas.reset_ledger import entropy, joint


class Batch(unittest.TestCase):
    def test_interval(self):
        for m in (3, 6, 9, 12):
            for r in (F(0), F(1), F(13, 20), F(1, 2)):
                p = distribution(m, r)
                self.assertEqual(sum(p.values()), 1)
                k = m//3
                tv = sum(abs(p[w]-r**sum(w)*(1-r)**(k-sum(w)))
                         for w in product(range(2), repeat=k))/2
                self.assertLessEqual(tv, 2**k * F(3, 4)**m)

    def test_raw_ledger_including_overflow(self):
        m, r, e = 3, F(13, 20), .2
        seeds, block = distribution(m, r), law(3, e)
        words = {(t,)+a+b+c: float(prob)*block[a]*block[b]*block[c]
                 for t, prob in seeds.items() for a,b,c in product(block, repeat=3)}

        def update(i, state, x):
            if i == 0:
                return (), 0, x
            if i % 3 == 1:
                return state, x
            if i % 3 == 2:
                ((h, n, t), p) = state
                if not p and x:
                    return (h+(0,), n+1, t[1:]), (t[0] if t else 0)
                return (h+(p*x,), n, t), p*(1-x)
            return state[0]

        for w in words:
            s = 0
            for i, x in enumerate(w):
                s = update(i, s, x)
                if i and i % 3 == 0:
                    self.assertEqual(s[0][-1], w[i-2]*w[i-1])
        total = sum(joint(words, update))-entropy(seeds.values())
        self.assertAlmostEqual(total, sum(audit(m, r, e)))

    def test_finite_improvement(self):
        deployed = excess(.2, .65)+overhead(5000)
        self.assertLess(deployed, excess(.2, .75))
        self.assertLess((.5+49*deployed)/50, excess(.2, .75))
        self.assertEqual(len(tape((0, 1)*2500, F(13, 20))), 1666)
