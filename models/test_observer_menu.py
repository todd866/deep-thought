import unittest
from fractions import Fraction as F

from observer_menu import TICKS, FREE_TICKS, SIX_TICKS, minimum, unknown_phase


class Menu(unittest.TestCase):
    def test_certificate(self):
        count, x = minimum()
        self.assertEqual(len(TICKS), 32)
        self.assertEqual((count, x), (11, F(1280, 177)))
        self.assertEqual(sum(F(1, 6) < (x*t/1024) % 1 < F(5, 6)
                             for t in TICKS), count)

    def test_coincident_edges(self):
        # One slot ends just when the other begins at frequency 2.
        self.assertEqual(minimum([5, 1], 12, 3), (0, F(2)))

    def test_endpoints_and_repeats(self):
        self.assertEqual(minimum([1], 6, 2), (0, F(1)))
        self.assertEqual(minimum([1], 4, F(10, 3)), (0, F(10, 3)))
        self.assertEqual(minimum([0, 1, 1], 4, 3), (2, F(1)))

    def test_unknown_phase(self):
        for ticks, expected in ((TICKS, 9), (FREE_TICKS, 11)):
            count, x, p = unknown_phase(ticks)
            self.assertEqual(count, expected)
            self.assertTrue(1 <= x <= 256)
            self.assertEqual(sum(F(1, 6) < (x*t/1024 + p) % 1 < F(5, 6)
                                 for t in ticks), count)

    def test_six_times(self):
        self.assertEqual(unknown_phase(SIX_TICKS, 257), (1, F(1), F(5, 6)))
        self.assertEqual(unknown_phase(SIX_TICKS, 258)[0], 0)
        self.assertEqual(unknown_phase(SIX_TICKS, 257, 257)[0], 0)
        # Independent check. At the first failure the enclosing arc has
        # width exactly 1/3, with two distinct points on its endpoints.
        times = {F(1), F(256)}
        for a in SIX_TICKS:
            for b in SIX_TICKS:
                if b <= a:
                    continue
                for k in range(1, 3*(b-a)+1):
                    if k % 3:
                        x = F(257*k, 3*(b-a))
                        if 1 <= x <= 256:
                            times.add(x)
        for x in times:
            phases = sorted((x*t/257) % 1 for t in SIX_TICKS)
            self.assertLess(max(b-a for a, b in zip(phases, phases[1:]+[phases[0]+1])),
                            F(2, 3), x)

    def test_closed_arc(self):
        # Both endpoints fail at equality. Duplicates retain their weight.
        self.assertEqual(unknown_phase([0, 1], 3, 1)[0], 0)
        self.assertEqual(unknown_phase([0, 0, 1], 2, 1)[0], 1)
        self.assertEqual(unknown_phase([0, 1], 2, F(4, 3))[0], 0)
        self.assertEqual(unknown_phase([1, 1], 2, 2)[0], 0)

    def test_grid_blindness(self):
        self.assertEqual(minimum(TICKS, 1024, 1024)[0], 0)


if __name__ == "__main__":
    unittest.main()
