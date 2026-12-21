"""Local backwards reconstruction from a perturbed output neighbourhood."""
import random
import unittest
from atlas.test_slip_relays import advance


def mask(z, i, radius):
    y, counter, bits = z
    return (tuple(p if abs(i-j) <= radius else 0 for j, p in enumerate(y)),
            counter if i <= radius else 0,
            tuple(p if abs(i-(3*j+3)) <= radius else 0 for j, p in enumerate(bits)))


class Cone(unittest.TestCase):
    def test_witness(self):
        a = advance((2, 2, 2, 2, 2), 1, (0,))
        b = advance((0, 8, 8, 2, 2), 1, (0,))
        self.assertEqual(a[0][1:4], (9, 9, 2))
        self.assertEqual(mask(a, 2, 1), mask(b, 2, 1))
        self.assertNotEqual(advance(*a, inverse=True)[0][2], advance(*b, inverse=True)[0][2])

    def test_erasing_exterior(self):
        rng = random.Random(8731)
        for m in range(12):
            n = 3*m+2
            for _ in range(30):
                y = (tuple(rng.randrange(14) for _ in range(n)), rng.randrange(2*n),
                     tuple(rng.randrange(2) for _ in range(m)))
                x = advance(*y, inverse=True)[0]
                for i in range(n):
                    self.assertEqual(advance(*mask(y, i, 2), inverse=True)[0][i], x[i])

    def test_synced_radius_one(self):
        from itertools import product
        seen = {}
        for t in range(10):
            for x in product((0, 2, 8), repeat=5):
                z = advance(x, t, (t % 2,))
                for i in range(5):
                    key = i, mask(z, i, 1)
                    self.assertEqual(seen.setdefault(key, x[i]), x[i])
