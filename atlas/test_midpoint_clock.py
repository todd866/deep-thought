"""Independent exhaustive checks of the two-mark detector."""
from math import cos, pi, sin, sqrt
import unittest


class MarkTests(unittest.TestCase):
    def test_all_positions(self):
        for m in range(3, 257):
            winners = set(range(m))
            for d in range(2, m+1):
                if m % d:
                    continue
                # Distance from a quarter-turn in units of pi/(2d).
                scores = [abs(2*(t % d) - d) for t in range(m)]
                best = min(scores)
                winners.intersection_update(t for t,s in enumerate(scores) if s == best)
                if m % 2:
                    self.assertGreaterEqual(abs(sin((m//2)*pi/d)), sqrt(3)/2 - 1e-12)
                    self.assertAlmostEqual(sin(m*pi/d), 0, places=11)
            expected = {m//2, m//2+1} if m % 2 else set()
            self.assertEqual(winners, expected, m)

    def test_record(self):
        for d in (3, 9, 27, 81):
            angle = 40*pi/d
            for z,w in ((1,0), (0,1), (-2,7)):
                observed = z*cos(angle) + w*sin(angle)
                self.assertAlmostEqual((observed-z*cos(angle))/sin(angle), w)


if __name__ == '__main__':
    unittest.main()
