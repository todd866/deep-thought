"""Numerical noise-radius checks for discrete-time collective velocity recall."""
from itertools import product
import math
import random
import unittest

from atlas.test_recall_sampling import frequencies, readout


def radius_bound(n, r):
    return math.pi * r * (r + 1) / (20.0 * (n + 1))


def local_diff(t, prefix, drift, omegas):
    return sum(
        readout(t, (c,), drift, (w,)) - readout(t, (0.0,), drift, (w,))
        for c, w in zip(prefix, omegas)
    )


class RecallNoiseTest(unittest.TestCase):
    def test_first_r_patterns_within_radius_bound(self):
        rng = random.Random(20261220)
        for n in (1, 3, 6, 12, 32, 64):
            omegas = frequencies(n)
            times = [0.0, 0.37, 1.0, (n + 1) / 2.0, n + 0.25, -3.7] + [
                rng.uniform(-50.0, 50.0) for _ in range(4)
            ]
            for r in range(1, min(6, n) + 1):
                bound = radius_bound(n, r)
                tail = [rng.uniform(-3.0, 3.0) for _ in range(n - r)]
                base_shapes = [0.0] * r + tail
                for drift in (0.0, 1.75):
                    for t in times:
                        base_val = readout(t, base_shapes, drift, omegas)
                        for pattern in product((-3.0, 3.0), repeat=r):
                            full_diff = (
                                readout(t, list(pattern) + tail, drift, omegas) - base_val
                            )
                            loc = local_diff(t, pattern, drift, omegas)
                            self.assertAlmostEqual(full_diff, loc, places=11)
                            self.assertLessEqual(abs(loc), bound + 1e-15)
                            self.assertLessEqual(abs(full_diff), bound + 1e-11)

    def test_first_mode_hits_exact_radius(self):
        rng = random.Random(20261221)
        for n in (1, 2, 3, 6, 16, 64, 3141):
            omegas = frequencies(n)
            t = (n + 1) / 2.0
            expected = math.pi / (10.0 * (n + 1))
            self.assertAlmostEqual(radius_bound(n, 1), expected, places=15)
            tail = [rng.uniform(-3.0, 3.0) for _ in range(n - 1)] if n <= 64 else None
            for drift in (0.0, 0.75, 12.5):
                for c in (-3.0, 3.0):
                    loc = local_diff(t, (c,), drift, omegas)
                    self.assertAlmostEqual(loc, (-c / 3.0) * expected, places=14)
                    self.assertAlmostEqual(abs(loc), expected, places=14)
                    if tail is not None:
                        full = (
                            readout(t, [c] + tail, drift, omegas)
                            - readout(t, [0.0] + tail, drift, omegas)
                        )
                        self.assertAlmostEqual(full, loc, places=11)

    def test_five_modes_force_separation(self):
        n, r = 3141, 5
        t = (n + 1) / (2 * r)
        omegas = frequencies(n)
        hi = local_diff(t, [-3.0] * r, 1.25, omegas)
        lo = local_diff(t, [3.0] * r, 1.25, omegas)
        self.assertGreater(hi - lo, 2 * 0.001)

    def test_r4_n3141_within_noise_001(self):
        n, r, noise = 3141, 4, 0.001
        omegas = frequencies(n)
        bound = radius_bound(n, r)
        self.assertLess(bound, noise)
        self.assertGreater(radius_bound(n - 1, r), noise)

        rng = random.Random(20261222)
        tail = [rng.uniform(-3.0, 3.0) for _ in range(n - r)]
        sample_pat = (3.0, -3.0, 3.0, -3.0)
        for t in (1.25, (n + 1) / 2.0):
            full = (
                readout(t, list(sample_pat) + tail, 1.25, omegas)
                - readout(t, [0.0] * r + tail, 1.25, omegas)
            )
            self.assertAlmostEqual(full, local_diff(t, sample_pat, 1.25, omegas), places=11)

        times = [0.0, 0.5, 1.0, (n + 1) / 4.0, (n + 1) / 2.0, float(n), -17.3] + [
            rng.uniform(-1e4, 1e4) for _ in range(25)
        ]
        for drift in (0.0, 2.5):
            for t in times:
                for pattern in product((-3.0, 3.0), repeat=r):
                    diff = local_diff(t, pattern, drift, omegas)
                    self.assertLessEqual(abs(diff), bound)
                    self.assertLess(abs(diff), noise)


if __name__ == "__main__":
    unittest.main()
