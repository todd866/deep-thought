"""Exact Fraction checks for sharpness of the 1/m nonnegative factorisation threshold."""
from fractions import Fraction as Q
from itertools import product
import unittest


def unit_vec(m, idx):
    return tuple(Q(1 if i == idx else 0) for i in range(m))


def pair_and_individual_channels(m, delta=Q(0)):
    """Build m-1 pair channels (1+delta)*e0 + ej and m-1 individual ej for j > 0."""
    pairs = [
        tuple(Q(1) + delta if i == 0 else (Q(1) if i == j else Q(0)) for i in range(m))
        for j in range(1, m)
    ]
    singles = [unit_vec(m, j) for j in range(1, m)]
    return pairs + singles


def apply_channels(channels, weights):
    m = len(channels[0])
    return tuple(
        sum((col[i] * w for col, w in zip(channels, weights)), Q(0))
        for i in range(m)
    )


def encode_pattern(m, pattern, delta=Q(0)):
    """Return nonnegative channel weights for a binary target pattern in {0, 1}^m."""
    e0 = unit_vec(m, 0)
    if pattern == e0:
        w = Q(1, m) if delta == 0 else Q(1) / (Q(m) + (m - 1) * delta)
        return [w] * (m - 1) + [Q(0)] * (m - 1)

    if pattern[0] == 0:
        return [Q(0)] * (m - 1) + [pattern[j] for j in range(1, m)]

    pivot = next(j for j in range(1, m) if pattern[j] == 1)
    pair_weight = Q(1) / (Q(1) + delta)
    pair_weights = [pair_weight if j == pivot else Q(0) for j in range(1, m)]
    single_weights = [
        Q(1) - pair_weight if j == pivot else pattern[j]
        for j in range(1, m)
    ]
    return pair_weights + single_weights


def max_error(approx, target):
    return max(abs(a - t) for a, t in zip(approx, target))


class DominanceEdgeTest(unittest.TestCase):
    def test_dominance_edge_binary_cube(self):
        for m in range(2, 9):
            channels = pair_and_individual_channels(m)
            self.assertEqual(len(channels), 2 * (m - 1))

            # Nonnegativity and absence of strict dominance for row 0 on every channel.
            for col in channels:
                self.assertEqual(len(col), m)
                self.assertTrue(all(entry >= Q(0) for entry in col))
                self.assertLessEqual(col[0], sum(col[1:], Q(0)))

            # Pair channels sit exactly on the dominance edge; individual channels sit below it.
            for col in channels[: m - 1]:
                self.assertEqual(col[0], Q(1))
                self.assertEqual(sum(col[1:], Q(0)), Q(1))
            for col in channels[m - 1 :]:
                self.assertEqual(col[0], Q(0))
                self.assertEqual(sum(col[1:], Q(0)), Q(1))

            e0 = unit_vec(m, 0)
            patterns = list(product((Q(0), Q(1)), repeat=m))
            self.assertEqual(len(patterns), 1 << m)

            exact_count = 0
            worst_error = Q(0)
            for pattern in patterns:
                weights = encode_pattern(m, pattern)
                self.assertEqual(len(weights), len(channels))
                self.assertTrue(all(w >= Q(0) for w in weights))

                approx = apply_channels(channels, weights)
                self.assertTrue(all(val >= Q(0) for val in approx))
                err = max_error(approx, pattern)
                worst_error = max(worst_error, err)

                if pattern == e0:
                    self.assertEqual(weights, [Q(1, m)] * (m - 1) + [Q(0)] * (m - 1))
                    expected_approx = (Q(m - 1, m),) + (Q(1, m),) * (m - 1)
                    self.assertEqual(approx, expected_approx)
                    self.assertEqual([abs(a - t) for a, t in zip(approx, pattern)], [Q(1, m)] * m)
                    self.assertEqual(err, Q(1, m))
                else:
                    self.assertEqual(approx, pattern)
                    self.assertEqual(err, Q(0))
                    exact_count += 1

            self.assertEqual(exact_count, (1 << m) - 1)
            self.assertEqual(worst_error, Q(1, m))

    def test_isolated_e0_optimality_and_strict_dominance_drop(self):
        for m in range(2, 9):
            channels = pair_and_individual_channels(m)
            e0 = unit_vec(m, 0)
            base_weights = encode_pattern(m, e0)
            base_approx = apply_channels(channels, base_weights)

            # At the dominance edge, row 0 never exceeds the sum of the other rows.
            self.assertEqual(base_approx[0], sum(base_approx[1:], Q(0)))
            self.assertEqual(max_error(base_approx, e0), Q(1, m))

            # Every feasible single-channel perturbation around base_weights worsens max error.
            step = Q(1, 2 * m)
            for k in range(len(channels)):
                for delta in (step, -step):
                    cand = list(base_weights)
                    cand[k] += delta
                    if cand[k] < Q(0):
                        continue
                    approx = apply_channels(channels, cand)
                    self.assertLessEqual(approx[0], sum(approx[1:], Q(0)))
                    self.assertGreater(max_error(approx, e0), Q(1, m))

            # Any positive strict dominance on pair channels immediately drops max error below 1/m.
            delta = Q(1, 10)
            dominant_channels = pair_and_individual_channels(m, delta=delta)
            for col in dominant_channels[: m - 1]:
                self.assertGreater(col[0], sum(col[1:], Q(0)))

            expected_e0_err = Q(1) / (Q(m) + (m - 1) * delta)
            self.assertLess(expected_e0_err, Q(1, m))
            for pattern in product((Q(0), Q(1)), repeat=m):
                weights = encode_pattern(m, pattern, delta=delta)
                self.assertTrue(all(w >= Q(0) for w in weights))
                approx = apply_channels(dominant_channels, weights)
                err = max_error(approx, pattern)
                if pattern == e0:
                    self.assertEqual(err, expected_e0_err)
                else:
                    self.assertEqual(err, Q(0))


if __name__ == "__main__":
    unittest.main()
