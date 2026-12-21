"""Independent checks of the neighbourhood bound at unit pinning."""
import unittest
from fractions import Fraction as F


def ring_force(h):
    return [2*x-(h[i-1]+h[(i+1) % len(h)])/2 for i, x in enumerate(h)]


class Local(unittest.TestCase):
    def test_tight_neighbour_sink_for_half_turn(self):
        for n in (2, 4, 5, 16):
            for k in range(17):
                r = F(k, 128)
                h = [F(0)]*(2*n)
                h[0], h[1], h[-1] = F(1, 2), r, r
                f = ring_force(h)
                sink = sum(max(0, -f[j]) for j in (1, -1))
                extra = sum(x*x for x in h)-F(1, 4)
                self.assertEqual((F(1, 2)-sink)**2, 8*extra)

    def test_dense_witness_on_ring(self):
        for n in range(2, 101):
            h = [F(1, 2)] + [F(1, 4*n)]*(2*n-1)
            f = ring_force(h)
            extra = sum(x*x for x in h)-F(1, 4)
            self.assertEqual(extra < F(1, 32), n >= 4)
            if n >= 4:
                self.assertLess(f[1], 0)
                self.assertLess(f[-1], 0)
            dense = [2*u-(sum(h)-u)/(2*n-1) for u in h[:2]]
            self.assertEqual(dense, [1-h[1], 0])
