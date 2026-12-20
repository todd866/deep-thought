"""Independent boundary-matrix checks over F₂ at both critical radii."""
from itertools import product
from unittest import TestCase

from atlas.test_phase_cube import masks


def boundary(chain):
    result = set()
    for face in chain:
        for j in range(len(face)):
            result.symmetric_difference_update([face[:j]+face[j+1:]])
    return result


def rank(faces):
    pivots = {}
    for face in faces:
        col = boundary([face])
        while col:
            pivot = max(col)
            if pivot not in pivots:
                pivots[pivot] = col
                break
            col ^= pivots[pivot]
    return len(pivots)


class PhaseSphereTest(TestCase):
    def test_persistence(self):
        for q in range(2, 6):
            poles = [tuple(a if i == j else 0 for j in range(q))
                     for i in range(q) for a in (-10, 10)]
            shell = {tuple(2*i+b for i, b in enumerate(row))
                     for row in product(range(2), repeat=q)}
            self.assertFalse(boundary(shell))
            cone = {(0,)+s for s in shell if 0 not in s}
            self.assertEqual(boundary(cone), shell)
            for d in (5, 6, 10, 11):
                faces = masks(poles, d)
                cycles = [f for f in faces if len(f) == q]
                fills = [f for f in faces if len(f) == q+1]
                betti = len(cycles)-rank(cycles)-rank(fills)
                self.assertEqual(betti, int(5 < d <= 10))
                self.assertEqual(shell <= faces, d > 5)
                self.assertEqual(cone <= faces, d > 10)
                self.assertEqual(len(faces), 1+2*q if d <= 5 else 3**q if d <= 10 else 4**q)
