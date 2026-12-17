"""Numerical controls. The symbolic bounds are in ObserverModes.lean and FINITE_ARCHIVE.md."""
from math import cos, sin, pi, sqrt, fsum
import unittest


def row(n, q):
    phases = [pi * (1 + (2*i + 1)/(4*n)) * q for i in range(n)]
    return [f(z) for z in phases for f in (cos, sin)]


def dot(a, b):
    return fsum(x*y for x, y in zip(a, b, strict=True))


class Modes(unittest.TestCase):
    def test_orthogonal_and_missing(self):
        for n in (1, 2, 3, 7, 16, 31):
            rows = [row(n, 2*j) for j in range(2*n)]
            for j, v in enumerate(rows):
                # Removing this sample hides the corresponding unit row.
                signal = [x/sqrt(n) for x in v]
                for k, w in enumerate(rows):
                    self.assertAlmostEqual(dot(signal, w), sqrt(n) if j == k else 0, 10)

    def test_flat_boundary(self):
        for n in (1, 3, 8, 13):
            rows = [row(n, 2*j) for j in range(2*n)]
            signs = [1 if j % 3 else -1 for j in range(2*n)]
            coef = [dot(col, signs)/(n*sqrt(2)) for col in zip(*rows)]
            self.assertAlmostEqual(dot(coef, coef), 1)
            for r in rows:
                self.assertAlmostEqual(abs(dot(r, coef))/2, 1/(2*sqrt(2)))

    def test_first_two_modes_cancel(self):
        for n in (2, 5, 32):
            for i in range(101):
                q = i*n/(100*pi*sqrt(2))
                r = row(n, q)
                self.assertLessEqual(abs(r[0]-r[2])/sqrt(2), 0.25)


if __name__ == "__main__":
    unittest.main()
