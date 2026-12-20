"""Exhaustive finite-circle controls for the continuous group argument."""
from collections import Counter
from itertools import product
from unittest import TestCase
from cmath import exp
from math import tau, prod
from atlas.test_relative_return import lift, measure


class Ensemble(TestCase):
    def test_all_omissions(self):
        for q,n in [(2,7),(3,5),(5,3),(7,2)]:
            for z in range(q):
                rows = [g + ((z-sum(g))%q,) for g in product(range(q), repeat=n)]
                for i in range(n+1):
                    self.assertEqual(Counter(x[:i]+x[i+1:] for x in rows),
                                     Counter(product(range(q), repeat=n)))
                for x in rows:
                    angles = []
                    for k in x:
                        p,r = measure(lift(1),lift(exp(1j*tau*k/q)))
                        angles.append(complex(p-2,r-2)/2)
                    self.assertAlmostEqual(prod(angles),exp(1j*tau*z/q))

    def test_scrambled_closure(self):
        q = 5
        for z in range(q):
            rows = list(product(range(q), repeat=3))
            # Draw the closing phase from an independent trial.
            outcomes = Counter((sum(x)+z-sum(y))%q for x in rows for y in rows)
            self.assertEqual(outcomes,Counter({k:q**5 for k in range(q)}))
