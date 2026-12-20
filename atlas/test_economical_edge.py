"""Exact Fraction checks for the minimum m+1 channel nonnegative factorisation boundary."""
from fractions import Fraction as Q
from itertools import product
import unittest


def economical_channels(m, clipped):
    """The clipped variant leaves the last row untouched."""
    shared = (Q(m - 1),) + (Q(1),) * (m - 1) + (Q(int(not clipped)),)
    units = tuple(
        tuple(Q(1 if i == j else 0) for i in range(m + 1))
        for j in range(1, m + 1)
    )
    return (shared,) + units


def apply_channels(channels, weights):
    n = len(channels[0])
    return tuple(
        sum((col[i] * w for col, w in zip(channels, weights)), Q(0))
        for i in range(n)
    )


def encode_target(m, target, col0):
    w0 = target[0] / Q(m)
    weights = [w0]
    for j in range(1, m + 1):
        contrib = col0[j] * w0
        weights.append(max(Q(0), target[j] - contrib))
    return weights


def owns_row(col, row, rows):
    others = sum((col[r] for r in rows if r != row), Q(0))
    return col[row] > others


def max_error(approx, target):
    return max(abs(a - t) for a, t in zip(approx, target))


class EconomicalEdgeTest(unittest.TestCase):
    def test_minimum_channel_factorisation_edge(self):
        for m, clipped in product(range(3, 9), (False, True)):
            channels = economical_channels(m, clipped)
            self.assertEqual(len(channels), m + 1)
            col0 = channels[0]

            for col in channels:
                self.assertEqual(len(col), m + 1)
                self.assertTrue(all(entry >= Q(0) for entry in col))

            selected = list(range(m))
            for col in channels:
                self.assertFalse(owns_row(col, 0, selected))

            patterns = list(product((Q(0), Q(1)), repeat=m + 1))
            worst = Q(0)
            for target in patterns:
                weights = (encode_target(m, target, col0) if clipped else
                           [target[0] / m, *target[1:]])
                self.assertEqual(len(weights), m + 1)
                self.assertTrue(all(w >= Q(0) for w in weights))

                approx = apply_channels(channels, weights)
                err = max_error(approx, target)
                worst = max(worst, err)
                if clipped:
                    self.assertEqual(approx[m], target[m])
                    self.assertTrue(all(0 <= v <= 1 for v in approx))
                else:
                    self.assertEqual(approx[0], target[0] - target[0] / m)
                    for j in range(1, m + 1):
                        self.assertEqual(approx[j], target[j] + target[0] / m)

            self.assertEqual(worst, Q(1, m))

            for drop in range(m + 1):
                kept = [r for r in range(m + 1) if r != drop]
                all_owned = all(any(owns_row(c, r, kept) for c in channels) for r in kept)
                self.assertEqual(all_owned, drop == 0 or (clipped and drop != m))


if __name__ == "__main__":
    unittest.main()
