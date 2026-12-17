from fractions import Fraction as F
import unittest

from models.observer_stopped import entropy, prefixes


class Stopped(unittest.TestCase):
    def test_prefixes(self):
        previous = None
        for k in range(16):
            law = dict(prefixes(k))
            self.assertEqual(sum(law.values()),1)
            self.assertEqual(sum(p*(p.denominator.bit_length()-1) for p in law.values()),entropy(k))
            if previous is not None:
                for w,p in previous.items():
                    self.assertEqual(law.get(w+"0",0)+law.get(w+"1",0),p)
            previous = law

    def test_powers(self):
        for r in range(101):
            self.assertEqual(entropy(2**r),1+F(r,2))
            self.assertEqual(entropy(2**r+1)-entropy(2**r),F(1,2**(r+1)))
