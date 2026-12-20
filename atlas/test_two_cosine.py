import cmath
import math
import unittest


def scores(n, radius, z):
    def score(i):
        raw = 4 * (n + 1) * (z.real + i * z.imag)
        weight = min(1, max(0, radius * n - i))
        return 1 + weight * (min(1, max(-1, raw)) - 1)
    return [score(i) for i in range(n)]


class TwoCosine(unittest.TestCase):
    def test_disk(self):
        for n in (1, 2, 3, 7, 16):
            for z in ([complex(-i, 1) / abs(complex(-i, 1)) for i in range(n)]
                      + [cmath.exp(2j * math.pi * i / 37) for i in range(37)]):
                self.assertEqual(scores(n, 0, z), [1] * n)
                for x, y in zip(scores(n, 1, z), scores(n, 1, -z)):
                    self.assertAlmostEqual(x, -y)
                for step in range(4 * n + 1):
                    values = scores(n, step / (4 * n), z)
                    self.assertLessEqual(sum(abs(x) < 1 for x in values), 2)

    def test_two_protected_phases(self):
        for n in (2, 3, 8, 64):
            self.assertEqual(scores(n, 1.5 / n, -1j), [0, 0] + [1] * (n - 2))
