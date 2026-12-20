"""Illustrative finite checks for shrinking shifted echoes on the 5^-j oscillator bank."""
import math
import random
import unittest

FIRST = (1.0,)
PAIR = (-1.0 / 25.0, 1.0)
CUBIC_COEFF = 4.0 / 625.0


def probe(n):
    return (math.tau / 5.0) * (5 ** n)


def signal_direct(coeffs, t):
    return math.fsum(
        c * (5.0 ** -j) * math.sin(t * (5.0 ** -j))
        for j, c in enumerate(coeffs)
    )


def phase_at_probe(j, n, d):
    # 5^-j * (probe(n) + d) mod 2*pi: modes j < n wrap by an exact integer turn.
    base = 0.0 if j < n else math.tau * (5.0 ** (n - j - 1))
    return base + d * (5.0 ** -j)


def signal_at_probe(coeffs, n, d):
    return math.fsum(
        c * (5.0 ** -j) * math.sin(phase_at_probe(j, n, d))
        for j, c in enumerate(coeffs)
    )


def diff_at_probe(coeffs, n, d):
    # Termwise difference cancels j < n identically before summing the j >= n tail.
    return math.fsum(
        c * (5.0 ** -j) * (
            math.sin(phase_at_probe(j, n, d)) - math.sin(d * (5.0 ** -j))
        )
        for j, c in enumerate(coeffs)
    )


def dyadic_block_sums(coeffs, shift_fn, max_exp):
    # Stable per-block sums over [2^k, 2^(k+1)) for k = 1..max_exp (tail n >= 2).
    return [
        math.fsum(
            signal_at_probe(coeffs, n, shift_fn(n)) ** 2
            for n in range(1 << k, 1 << (k + 1))
        )
        for k in range(1, max_exp + 1)
    ]


def sqrt_shift(n):
    return 1.0 / math.sqrt(n + 1)


def log_shift(n):
    return 1.0 / math.log(n + 2)


class ShrinkingEchoTest(unittest.TestCase):
    def test_modular_phase_matches_direct_and_tiny_shifts(self):
        rng = random.Random(20261220)
        coeffs = [rng.uniform(-1.0, 1.0) for _ in range(16)]
        for n in range(5):
            for d in (0.0, 1e-4, -0.13, 0.27):
                self.assertAlmostEqual(
                    signal_at_probe(coeffs, n, d),
                    signal_direct(coeffs, probe(n) + d),
                    places=12,
                )

        # At huge n and tiny d, modular phase preserves exact prefix invariance.
        for n in (25, 60, 150):
            for d in (0.0, 1e-30, -1e-18, 1e-12, 1e-7):
                self.assertEqual(diff_at_probe(coeffs, n, d), 0.0)
                self.assertEqual(
                    signal_at_probe(coeffs, n, d),
                    signal_direct(coeffs, d),
                )

    def test_probe_shift_bound_for_bounded_shapes(self):
        rng = random.Random(20261221)
        shifts = (0.0, 1e-30, -1e-15, 1e-9, 1e-4, 0.23, -0.41)
        for n in (0, 1, 2, 5, 12, 30, 80, 150):
            bound = 2.5 * (5.0 ** -n)
            lengths = sorted({max(1, n), n + 1, n + 12})
            for length in lengths:
                shapes = (
                    [1.0] * length,
                    [-1.0] * length,
                    [(-1.0) ** j for j in range(length)],
                    [1.0 / (j + 1) for j in range(length)],
                    [0.0] * min(n, length - 1) + [1.0] * max(1, length - n),
                    [rng.uniform(-1.0, 1.0) for _ in range(length)],
                )
                for coeffs in shapes:
                    for d in shifts:
                        diff = diff_at_probe(coeffs, n, d)
                        self.assertLessEqual(abs(diff), bound)
                        self.assertAlmostEqual(
                            signal_at_probe(coeffs, n, d) - signal_direct(coeffs, d),
                            diff,
                            places=14,
                        )

    def test_cancelling_pair_cubic_residual(self):
        # First mode has slope 1; PAIR cancels linear slope (-1/25 + 1/25 = 0)
        # leaving (4/625) d^3 - O(d^5) once both modes wrap (n >= 2).
        for n in (2, 10, 80):
            for d in (0.5, 0.1, 0.01, 0.001):
                first_val = signal_at_probe(FIRST, n, d)
                pair_val = signal_at_probe(PAIR, n, d)
                self.assertEqual(first_val, math.sin(d))
                self.assertGreater(pair_val, 0.0)
                self.assertLess(pair_val, CUBIC_COEFF * (d ** 3))
                self.assertLess(pair_val, 0.01 * (d ** 2) * first_val)
            self.assertAlmostEqual(
                signal_at_probe(PAIR, n, 1e-2) / (1e-2 ** 3),
                CUBIC_COEFF,
                places=5,
            )
            self.assertAlmostEqual(
                signal_at_probe(PAIR, n, 1e-3) / (1e-3 ** 3),
                CUBIC_COEFF,
                places=7,
            )

    def test_cumulative_squared_response_by_blocks(self):
        max_exp = 15  # covers tail n in [2, 2^16)
        first_sqrt = dyadic_block_sums(FIRST, sqrt_shift, max_exp)
        pair_sqrt = dyadic_block_sums(PAIR, sqrt_shift, max_exp)
        first_log = dyadic_block_sums(FIRST, log_shift, max_exp)
        pair_log = dyadic_block_sums(PAIR, log_shift, max_exp)

        # Stable block summation matches direct fsum on the same tail window.
        self.assertAlmostEqual(
            math.fsum(pair_sqrt),
            math.fsum(
                signal_at_probe(PAIR, n, sqrt_shift(n)) ** 2
                for n in range(2, 1 << (max_exp + 1))
            ),
            places=15,
        )

        # Under 1/sqrt(n+1): first mode adds ~ln(2) per doubling (diverges),
        # while cancelling pair shrinks by ~4x per doubling (converges).
        self.assertAlmostEqual(first_sqrt[-1], math.log(2.0), places=3)
        self.assertGreater(math.fsum(first_sqrt), 10.0)

        for i in range(4, len(pair_sqrt) - 1):
            ratio = pair_sqrt[i] / pair_sqrt[i + 1]
            self.assertGreater(ratio, 3.8)
            self.assertLess(ratio, 4.01)
        self.assertLess(pair_sqrt[-1], 1e-13)
        # Cubic upper bound on tail sum: (4/625)^2 * sum_{n>=2} (n+1)^-3 < 3.16e-6.
        self.assertLess(math.fsum(pair_sqrt), 3.2e-6)

        # Under 1/log(n+2): first mode blocks grow throughout, and pair blocks
        # turn upward past e^6 ~ 403 (k >= 8, index >= 7), indicating divergence.
        for i in range(len(first_log) - 1):
            self.assertLess(first_log[i], first_log[i + 1])
        self.assertGreater(math.fsum(first_log), 50.0 * math.fsum(first_sqrt))

        for i in range(7, len(pair_log) - 1):
            self.assertLess(pair_log[i], pair_log[i + 1])
        self.assertGreater(pair_log[-1], 1e7 * pair_sqrt[-1])
        self.assertGreater(math.fsum(pair_log), 5.0 * math.fsum(pair_sqrt))


if __name__ == "__main__":
    unittest.main()
