"""Check release probabilities against a finite hitting problem and actual lamp paths."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod
import unittest

from atlas.test_cut_machine import edge, step


def between(b, start, top):
    """Solve for first hitting top rather than zero by tridiagonal elimination."""
    if not 0 < start < top:
        raise ValueError("start must be strictly between the boundaries")
    # Row i says u_i = slope[i] * u_(i+1), after eliminating the previous row.
    slope = [F(0)]
    for _ in range(1, top):
        slope.append(F(b) / (b + 1 - slope[-1]))
    return prod(slope[start:])


def staged(b, waits):
    # Releasing j at depth j+waits[j-1] protects against a return to depth j-1.
    reached = prod(between(b, k + 1, h + 2) for k, h in zip(waits, waits[1:]))
    return reached * (1 - F(1, b) ** (waits[-1]+1))


def formula(b, waits):
    def escape(d):
        return 1 - F(1, b) ** d
    return escape(waits[0]+1) * prod(escape(k+1) / escape(k+2) for k in waits[1:])


class TestCutArchive(unittest.TestCase):
    def test_variable_release(self):
        for b in (2, 3, 5):
            for n in range(1, 6):
                for waits in combinations_with_replacement(range(5), n):
                    self.assertEqual(staged(b, waits), formula(b, waits))

    def test_zero_buffer_and_ten_spare_edges(self):
        self.assertEqual(formula(2, [0] * 6), F(1, 2) * F(2, 3)**5)
        self.assertEqual(formula(2, [10] * 20), F(2047, 2048) * F(4094, 4095)**19)
        for b in (2, 3, 5):
            self.assertEqual(between(b, 4, 17), (1 - F(1, b**4)) / (1 - F(1, b**17)))
        self.assertEqual(between(1, 4, 17), F(4, 17))

    def test_prefix_and_deadlines(self):
        # Compare edge identities, not whether an overwrite happens to match the old bit.
        for moves in product(range(3), repeat=7):
            route = [()]
            for c in moves:
                route.append(step(route[-1], c))
            crossed = [edge(a, b) for a, b in zip(route, route[1:])]
            peak = max(map(len, route))
            for j in range(1, peak + 1):
                earlier_survived = False
                for t, w in enumerate(route):
                    if len(w) < j:
                        continue
                    survives = all(w[:k] not in crossed[t:] for k in range(1, j+1))
                    self.assertEqual(survives, min(map(len, route[t:])) >= j)
                    if earlier_survived:
                        self.assertTrue(survives)
                    earlier_survived |= survives
