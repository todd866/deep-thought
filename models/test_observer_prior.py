"""Exhaust the finite decision trees and independently check the sharp bound."""
from fractions import Fraction
import unittest

from models.observer_prior import dot, frontier, vertices


class Prior(unittest.TestCase):
    def test_lean_premises(self):
        fixed = set(frontier(False))
        self.assertTrue({(0,44,144), (16,40,144), (48,20,144), (63,144,0)} <= fixed)
        self.assertEqual(set(frontier(True)) - fixed, {(12,44,144), (44,24,144)})

    def test_optima(self):
        fixed = frontier(False)
        candidates = set(vertices(fixed))
        for p, expected in [((12,44,144), (Fraction(12,1183), (144,576,463))),
                            ((44,24,144), (Fraction(12,2939), (720,1152,1067)))]:
            def gain(w):
                return Fraction(dot(p,w) - max(dot(q,w) for q in fixed), 144*sum(w))
            self.assertEqual(max((gain(w),w) for w in candidates), expected)

    def test_equal_priors(self):
        self.assertEqual(max(map(sum, frontier(False))), max(map(sum, frontier(True))))
