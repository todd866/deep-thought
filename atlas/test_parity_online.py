from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
import unittest
from atlas.parity_online import Memory, queue, rank, rate
from atlas.parity_ledger import law
from atlas.parity_envelope import slope4
from atlas.reset_ledger import entropy, joint


class Online(unittest.TestCase):
    def test_uniform_conditional_rank(self):
        for n in range(10):
            by_weight = defaultdict(list)
            for h in product(range(2), repeat=n):
                by_weight[sum(h)].append(rank(h))
            for w, group in by_weight.items():
                size = comb(n, w)
                self.assertEqual(group, [(i, size) for i in range(size)])

    def test_grid(self):
        for m in range(2, 24):
            n = m*(m-1)//2
            self.assertEqual(rate(m, 0), 1)
            for s in range(1, n//8+2):
                e = min(.5, 4*s/n)
                r = rate(m, s)
                if r < 1:
                    self.assertGreaterEqual(slope4(e, float(r)), -1e-12)
                if r > F(1, m):
                    self.assertLessEqual(slope4(e, float(r-F(1, m))), 1e-12)

    def test_conditional_coupling(self):
        for m in (6, 9, 12):
            rows = defaultdict(Counter)
            r = rate(m, 1)
            for h in product(range(2), repeat=m-1):
                rows[sum(h)][queue(h, 1)] += 1
            for w, counts in rows.items():
                n = comb(m-1, w)
                k = m//3
                tv = sum(abs(F(counts[b], n)-r**sum(b)*(1-r)**(k-sum(b)))
                         for b in product(range(2), repeat=k))/2
                self.assertLessEqual(tv, F(2**k, n))

    def test_learning_charge(self):
        block = law(3, .2)
        words = {a+b+c: block[a]*block[b]*block[c]
                 for a,b,c in product(block, repeat=3)}
        tables = [Counter(), Counter()]

        def transition(learn):
            def step(i, s, x):
                if i % 3 == 0:
                    return (Memory(m=3, bits=(1,)) if i == 0 else s), x
                if i % 3 == 1:
                    return s[0].middle(s[1], x)
                return s[0].finish(x) if learn else s[0]
            return step

        for w, mass in words.items():
            s = 0
            for i, x in enumerate(w):
                s = transition(True)(i, s, x)
                if i % 3 == 2:
                    self.assertEqual(s.history[-1], w[i-2]*w[i-1])
            tables[0][s.history, s.samples] += mass
            tables[1][s.history] += mass
        delta = sum(joint(words, transition(True)))-sum(joint(words, transition(False)))
        self.assertAlmostEqual(delta, entropy(tables[0].values())-entropy(tables[1].values()))

    def test_schedule(self):
        s = Memory()
        total = 0
        for m in range(1, 18):
            s = s.prepare()
            self.assertEqual((s.m, s.past, len(s.bits)), (m, total, m//3))
            for i in range(m):
                p, y, z = i % 2, 1, int(i % 5 == 1)
                t, _ = s.middle(p, y)
                s = t.finish(z)
                total += p*y*z
                self.assertEqual(s.history[-1], p*y)
