"""Exact rational checks for the sharp thermal-reset bath optimum and bound."""
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
import unittest


def bath_weights(k: int, d: int, r: Fraction) -> list[Fraction]:
    weights = [Fraction(1)]
    for j in range(d + 1):
        layer_weight = Fraction(1, k**j) / r
        weights.extend(layer_weight for _ in range(k**j, k ** (j + 1)))
    return weights


def decompose_ratio(k: int, ratio: Fraction) -> tuple[int, Fraction]:
    d = 0
    r = ratio
    while r >= k:
        r /= k
        d += 1
    return d, r


def failure_bound(k: int, ratio: Fraction) -> Fraction:
    d, r = decompose_ratio(k, ratio)
    return Fraction(1) / (1 + d + r / (k - 1))


def brute_force_min_failure(weights: tuple[Fraction, ...], k: int = 2) -> Fraction:
    b_count = len(weights)
    # Pair p in 0..k*B-1 represents (age = p % k, bath = p // k).
    best_success = max(
        sum(
            (
                weights[p // k]
                for y, p in enumerate(assignment)
                if weights[p // k] <= k * weights[y]
            ),
            Fraction(0),
        )
        for assignment in permutations(range(k * b_count), b_count)
    )
    return Fraction(1) - best_success / (k * sum(weights, Fraction(0)))


class BathOptimumTest(unittest.TestCase):
    def test_sharp_bath_construction(self):
        for k in range(2, 6):
            ratios = (Fraction(1), Fraction(k + 1, 2), Fraction(k))
            for d in range(5):
                b_count = k ** (d + 1)
                for r in ratios:
                    weights = bath_weights(k, d, r)
                    self.assertEqual(len(weights), b_count)
                    self.assertEqual(weights[0], Fraction(1))
                    for j in range(d + 1):
                        expected_w = Fraction(1, k**j) / r
                        self.assertTrue(
                            all(w == expected_w for w in weights[k**j : k ** (j + 1)])
                        )
                    self.assertEqual(max(weights) / min(weights), k**d * r)

                    outputs = set()
                    fail_weight = Fraction(0)
                    for a in range(k):
                        for b in range(b_count):
                            out_a, out_b = divmod(k * b + a, b_count)
                            self.assertGreaterEqual(out_a, 0)
                            self.assertLess(out_a, k)
                            self.assertGreaterEqual(out_b, 0)
                            self.assertLess(out_b, b_count)
                            outputs.add((out_a, out_b))
                            if out_a == 0:
                                self.assertLessEqual(weights[b], k * weights[out_b])
                            else:
                                fail_weight += weights[b]

                    self.assertEqual(len(outputs), k * b_count)
                    failure = fail_weight / (k * sum(weights, Fraction(0)))
                    expected_failure = Fraction(1) / (1 + d + r / (k - 1))
                    self.assertIs(type(failure), Fraction)
                    self.assertEqual(failure, expected_failure)
                    self.assertEqual(
                        failure, failure_bound(k, max(weights) / min(weights))
                    )

    def test_general_failure_bound_four_state_k2(self):
        pool = (
            Fraction(1),
            Fraction(4, 5),
            Fraction(2, 3),
            Fraction(1, 2),
            Fraction(1, 3),
            Fraction(1, 5),
            Fraction(1, 7),
        )
        spectra = [(Fraction(1),) + rest for rest in combinations_with_replacement(pool, 3)]
        spectra.extend(
            [
                (Fraction(5, 3), Fraction(5, 3), Fraction(5, 3), Fraction(5, 3)),
                (Fraction(3, 7), Fraction(5, 2), Fraction(11, 6), Fraction(7, 13)),
                (Fraction(9, 4), Fraction(7, 5), Fraction(3, 11), Fraction(2, 25)),
                (Fraction(13, 11), Fraction(1, 17), Fraction(5, 6), Fraction(2, 3)),
                (Fraction(1), Fraction(1, 2), Fraction(1, 4), Fraction(1, 8)),
                (Fraction(1), Fraction(9, 10), Fraction(4, 5), Fraction(7, 10)),
                (Fraction(1), Fraction(3, 4), Fraction(3, 8), Fraction(3, 16)),
            ]
        )
        for weights in spectra:
            ratio = max(weights) / min(weights)
            d, r = decompose_ratio(2, ratio)
            self.assertEqual(2**d * r, ratio)
            self.assertGreaterEqual(r, Fraction(1))
            self.assertLess(r, Fraction(2))
            bound = failure_bound(2, ratio)
            min_failure = brute_force_min_failure(weights, k=2)
            self.assertIs(type(min_failure), Fraction)
            self.assertIs(type(bound), Fraction)
            self.assertGreaterEqual(min_failure, bound)

        # Sharp four-state baths attain the bound with exact equality (d=0 and d=1).
        for r in (Fraction(1), Fraction(5, 4), Fraction(3, 2), Fraction(7, 4), Fraction(2)):
            for weights in (
                (Fraction(1), Fraction(1), Fraction(1) / r, Fraction(1) / r),
                tuple(bath_weights(2, 1, r)),
            ):
                ratio = max(weights) / min(weights)
                self.assertEqual(
                    brute_force_min_failure(weights, k=2), failure_bound(2, ratio)
                )


if __name__ == "__main__":
    unittest.main()
