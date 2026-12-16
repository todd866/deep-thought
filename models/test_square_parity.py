"""Exact privacy, loss and weighted prefix bound for parity pads."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .square_parity import audit, run, seeds
else:
    from square_parity import audit, run, seeds


class ParityTests(unittest.TestCase):
    def test_equality(self):
        for n in range(1,5):
            for b in (F(0),F(1,3),F(1)):
                count,excess,losses = audit(n,b)
                self.assertEqual(count,2**(n-int(b==1)))
                self.assertEqual(excess,b/2)
                self.assertEqual(losses,(0,)*(n-1)+(b*F(2,3)**n/6,))
                self.assertEqual(sum(3*F(3,2)**t*l for t,l in enumerate(losses,1)),excess)

    def test_causality(self):
        for key,_ in seeds(3):
            seen = {}
            for rows in product(range(3),repeat=3):
                law,_ = run(rows,key)
                for t in (1,2):
                    for w in product((0,1),repeat=t):
                        p = sum(v for m,v in law.items() if m[:t]==w)
                        self.assertEqual(seen.setdefault((rows[:t],w),p),p)

    def test_rare_branch(self):
        for rows in product(range(3),repeat=4):
            _,loss = run(rows,(0,1,1,0))
            self.assertEqual(sum(loss),0 if 2 in rows else F(1,6))
