"""Exact support isometries for a compactly supported solenoidal field."""
from itertools import permutations, product
import unittest


def square(point):
    x, y, z = point
    return ((x,y,z), (-y,x,z), (-x,-y,z), (y,-x,z))


def distance2(a, b):
    return sum((x-y)**2 for x,y in zip(a,b))


class RigidBudget(unittest.TestCase):
    def test_two_twisted_squares(self):
        centres = square((3,0,0)) + square((2,1,4))
        distances = [[distance2(x,y) for y in centres] for x in centres]
        self.assertGreater(min(distances[i][j] for i in range(8) for j in range(i)), 4)
        # Distinct component radii forbid exchanging the layers.
        group = set()
        for lo, hi in product(permutations(range(4)), permutations(range(4,8))):
            p = lo + hi
            if all(distances[i][j] == distances[p[i]][p[j]]
                   for i in range(8) for j in range(i)):
                group.add(p)
        shifts = [tuple(i//4*4 + (i+s)%4 for i in range(8)) for s in range(4)]
        self.assertEqual(group, set(shifts))
        reversing = {p for p in group if all((p[i]-i)%2 for i in range(8))}
        self.assertEqual(reversing, {shifts[1], shifts[3]})
        for p in reversing:
            self.assertEqual(tuple(p[p[i]] for i in range(8)), shifts[2])
