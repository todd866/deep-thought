"""Numerical sanity checks for discrete-time collective velocity recall."""
import math
import random
import unittest

NS = (1, 2, 3, 5, 8, 16, 32, 64)


def frequencies(n):
    return [i * math.pi / (n + 1) for i in range(1, n + 1)]


def readout(t, shapes, drift, omegas):
    return sum(
        math.cos(t * w) - w * (1.5 + drift + c / 30.0) * math.sin(t * w)
        for c, w in zip(shapes, omegas)
    )


def recover(samples, drift, omegas):
    n = len(omegas)
    baseline = [readout(t, (0.0,) * n, drift, omegas) for t in range(1, n + 1)]
    delta = [y - b for y, b in zip(samples, baseline)]
    return [
        -60.0 / ((n + 1) * w) * sum(d * math.sin(t * w) for t, d in enumerate(delta, 1))
        for w in omegas
    ]


class RecallSamplingTest(unittest.TestCase):
    def test_discrete_sine_recovery(self):
        rng = random.Random(20261220)
        for n in NS:
            omegas = frequencies(n)
            cases = [
                [3.0 if i % 2 == 0 else -3.0 for i in range(n)],
                [-3.0 + 6.0 * i / max(1, n - 1) for i in range(n)],
                [rng.uniform(-3.0, 3.0) for _ in range(n)],
            ]
            for drift in (0.0, 0.75, 12.5):
                for shapes in cases:
                    self.assertTrue(all(-3.0 <= c <= 3.0 for c in shapes))
                    samples = [readout(t, shapes, drift, omegas) for t in range(1, n + 1)]
                    got = recover(samples, drift, omegas)
                    for expected, actual in zip(shapes, got):
                        self.assertAlmostEqual(actual, expected, places=9)

    def test_first_n_minus_1_samples_insufficient(self):
        for n in NS:
            omegas = frequencies(n)
            direction = [math.sin(n * w) / w for w in omegas]
            shapes_a = [-3.0 * x for x in direction]
            shapes_b = [3.0 * x for x in direction]
            self.assertTrue(all(-3.0 <= c <= 3.0 for c in shapes_a + shapes_b))
            self.assertNotEqual(shapes_a, shapes_b)
            for drift in (0.0, 2.3):
                samples_a = [readout(t, shapes_a, drift, omegas) for t in range(1, n + 1)]
                samples_b = [readout(t, shapes_b, drift, omegas) for t in range(1, n + 1)]
                for a, b in zip(samples_a[:-1], samples_b[:-1]):
                    self.assertAlmostEqual(a, b, places=9)
                self.assertAlmostEqual(samples_b[-1] - samples_a[-1], -(n + 1) / 10.0, places=9)
                for expected, samples in ((shapes_a, samples_a), (shapes_b, samples_b)):
                    for c_exp, c_got in zip(expected, recover(samples, drift, omegas)):
                        self.assertAlmostEqual(c_got, c_exp, places=9)

    def test_nyquist_aliasing_at_pi(self):
        for drift in (0.0, 1.4):
            for t in range(1, 21):
                vals = [readout(t, [c], drift, [math.pi]) for c in (-3.0, -1.0, 0.0, 3.0)]
                for v in vals:
                    self.assertAlmostEqual(v, (-1.0) ** t, places=12)
            half_gap = readout(0.5, [3.0], drift, [math.pi]) - readout(0.5, [-3.0], drift, [math.pi])
            self.assertAlmostEqual(half_gap, -math.pi / 5.0, places=12)

        for n in (2, 4, 16, 64):
            aliased_omegas = [i * math.pi / n for i in range(1, n + 1)]
            base = [(-1.0) ** i for i in range(n - 1)]
            shapes_a = base + [-3.0]
            shapes_b = base + [3.0]
            for t in range(1, 2 * n + 1):
                self.assertAlmostEqual(
                    readout(t, shapes_a, 1.25, aliased_omegas),
                    readout(t, shapes_b, 1.25, aliased_omegas),
                    places=11,
                )


if __name__ == "__main__":
    unittest.main()
