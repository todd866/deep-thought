"""Compare the rotor formula with the independent ordered flip construction."""
import unittest
from fractions import Fraction as F
from atlas.test_slip_drive import vertices, THIRD


def cell(n, t):
    k = min(n, t//2+1) if t else 0
    return tuple(THIRD-bit for j in range(n) for bit in (int(j >= k), int(j < t-k)))


def view(n, p):
    t = min(p, 4*n+2-p)
    if t == 0 or t == 2*n+1:
        return cell(n, max(0, t-1))
    return tuple((x+y)/2*(1-F(1, 2*n))-F(1, 12*n)
                 for x, y in zip(cell(n, t-1), cell(n, t)))


class Rotor(unittest.TestCase):
    def test_cycle(self):
        for n in (2, 3, 5, 10, 21):
            reference = list(vertices(n))
            orbit = [view(n, p) for p in range(4*n+2)]
            self.assertEqual(orbit, reference+reference[-2:0:-1])
            self.assertEqual(len(set(orbit)), 2*n+2)
            self.assertEqual(orbit[1], orbit[-1])
            self.assertNotEqual(orbit[2], orbit[0])
            self.assertEqual(len({(x, p <= 2*n+1) for p, x in enumerate(orbit)}), len(orbit))
            contrast = [sum(x[::2])-sum(x[1::2]) for x in orbit]
            self.assertEqual(contrast[0], -n)
            self.assertEqual(contrast[2*n+1], n)
            self.assertTrue(all(contrast[j] < contrast[j+1] for j in range(2*n+1)))
            self.assertEqual(len({(s, p <= 2*n+1) for p, s in enumerate(contrast)}), len(orbit))
