"""Controls for the two ways of measuring a phase-slip path."""
from fractions import Fraction as F
from unittest import TestCase

from atlas.test_clock_orbit import unit
from atlas.test_phase_slips import cut, errors, route


class SlipSpeedTest(TestCase):
    def test_simultaneous_interval(self):
        # Uniform rotation by t/3 turns. Every link has mismatch exp(-2πit).
        for t in (F(2, 5), F(1, 2), F(3, 5)):
            z = unit(-t)
            self.assertLess(abs(z+1), 1)
            for n in (8, 64, 1024):
                self.assertGreater(sum(abs(z-1)**2 for _ in range(n)), n)

    def test_weighted_speed_and_raw_acceleration(self):
        for n in (0, 8, 50, 120):
            t = cut(n+1)
            u = (t+cut(n+2))/2
            a = errors(route(n, t, n+1))
            b = errors(route(n, u, n+1))
            raw = abs(unit(a.get(n, 0))-unit(b[n]))/float(u-t)
            self.assertAlmostEqual(raw*2**-n, 16)
            self.assertGreater(raw, 2**n)

    def test_changes_at_separate_links(self):
        times = [cut(j+1)+(cut(j+2)-cut(j+1))*F(k, 6)
                 for j in range(12) for k in range(6)]+[F(1)]
        links = [errors(route(0, t, 14)) for t in times]
        for i, t in enumerate(times):
            for k in range(i+1, len(times)):
                a, b = links[i], links[k]
                support = set(a) | set(b)
                self.assertLessEqual(len(support), 2)
                change = sum(2**-j*abs(unit(a.get(j, 0))-unit(b.get(j, 0))) for j in support)
                self.assertLessEqual(change, 320*float(times[k]-t))
