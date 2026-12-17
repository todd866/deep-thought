"""Exact conditioning on the first bit and parity of the other 63 errors."""
import unittest
from fractions import Fraction as F
from itertools import product


def joint(coupled):
    p = F(1,100)
    r = (1-(1-2*p)**63)/2
    table = {}
    for first, rest, x in product(range(2), repeat=3):
        bias = (F(1) if rest else (F(1,2)-r)/(1-r)) if coupled else F(1,2)
        table[first,rest,x] = ((p if first else 1-p)*(r if rest else 1-r)
                               *(bias if x else 1-bias))
    return table


class Coupling(unittest.TestCase):
    def test_identical_error_law(self):
        base = joint(False)
        for linked in (False,True):
            table = joint(linked)
            self.assertTrue(all(v>=0 for v in table.values()))
            self.assertEqual(sum(table.values()),1)
            self.assertEqual(sum(v for (_,_,x),v in table.items() if x),F(1,2))
            for a,b in product(range(2), repeat=2):
                self.assertEqual(sum(table[a,b,x] for x in range(2)),
                                 sum(base[a,b,x] for x in range(2)))
            # Y1 is uniform. Other received bits are independently masked.
            for y in range(2):
                self.assertEqual(sum(v for (a,b,x),v in table.items() if a^x==y),F(1,2))
            success = sum(v for (a,b,x),v in table.items()
                          if (a^b)==((a^x) if linked else 0))
            half_bias = F(98,100)**64/2
            expected = 1-F(98,100)**63/2 if linked else F(1,2)+half_bias
            self.assertEqual(success,expected)
