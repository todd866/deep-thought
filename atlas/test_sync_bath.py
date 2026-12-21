"""Exact rational checks for the breadth-first tree sync-bath reset."""
from fractions import Fraction
from itertools import permutations, combinations_with_replacement
from math import log
import unittest


def bath_size(k: int, depth: int) -> int:
    return sum(k**j for j in range(depth + 1))


def bath_levels(k: int, depth: int) -> list[int]:
    return [j for j in range(depth + 1) for _ in range(k**j)]


def bath_weights(k: int, depth: int) -> list[Fraction]:
    levels = bath_levels(k, depth)
    return [Fraction(1, (depth + 1) * k**level) for level in levels]


def input_weights(k: int, depth: int) -> list[tuple[int, int, Fraction]]:
    node_weights = bath_weights(k, depth)
    return [
        (age, node, weight / k)
        for age in range(k)
        for node, weight in enumerate(node_weights)
    ]


def reset_map(age: int, node: int, k: int, b_count: int) -> tuple[int, int]:
    return divmod((k * node + age + 1) % (k * b_count), b_count)


def reset_success_mass(k: int, depth: int) -> Fraction:
    b_count = bath_size(k, depth)
    return sum(
        (
            weight
            for age, node, weight in input_weights(k, depth)
            if reset_map(age, node, k, b_count)[0] == 0
        ),
        Fraction(0),
    )


def top_b_input_mass(k: int, depth: int) -> Fraction:
    b_count = bath_size(k, depth)
    weights = sorted(
        (weight for _, _, weight in input_weights(k, depth)),
        reverse=True,
    )
    return sum(weights[:b_count], Fraction(0))


def brute_force_max_mass(k: int, depth: int, max_rise: int) -> Fraction:
    levels = bath_levels(k, depth)
    b_count = len(levels)
    weighted_inputs = input_weights(k, depth)
    best: Fraction | None = None
    for assignment in permutations(weighted_inputs, b_count):
        if all(
            levels[out_node] - levels[in_node] <= max_rise
            for out_node, (_, in_node, _) in enumerate(assignment)
        ):
            mass = sum((weight for _, _, weight in assignment), Fraction(0))
            if best is None or mass > best:
                best = mass
    assert best is not None
    return best


class SyncBathTest(unittest.TestCase):
    PARAMETER_GRID = [(k, d) for k, limit in enumerate((4, 6, 4, 3, 3), 1)
                      for d in range(limit + 1)]

    def test_range_bound_for_irregular_baths(self):
        # Assign distinct input pairs to every blank destination. A pair that
        # exceeds the energy cap contributes zero, so failures are allowed.
        for rest in combinations_with_replacement(range(6), 3):
            levels = (0,) + rest
            weights = [2**(5-j) for j in levels]
            best = max(sum(weights[b//2] for j, b in zip(levels, assignment)
                           if j <= levels[b//2]+1)
                       for assignment in permutations(range(8), 4))
            error = 1 - Fraction(best, 2*sum(weights))
            self.assertGreaterEqual(float(error), log(2)/(1+(1+max(levels))*log(2)))

    def test_bath_tree_structure_and_weights(self):
        for k, depth in self.PARAMETER_GRID:
            b_count = bath_size(k, depth)
            levels = bath_levels(k, depth)
            node_weights = bath_weights(k, depth)
            weighted_inputs = input_weights(k, depth)

            self.assertEqual(len(levels), b_count)
            self.assertEqual(len(node_weights), b_count)
            self.assertEqual(len(weighted_inputs), k * b_count)
            for j in range(depth + 1):
                self.assertEqual(levels.count(j), k**j)

            self.assertEqual(sum(node_weights, Fraction(0)), Fraction(1))
            self.assertEqual(
                sum((weight for _, _, weight in weighted_inputs), Fraction(0)),
                Fraction(1),
            )
            self.assertEqual(
                min(node_weights),
                Fraction(1, (depth + 1) * k**depth),
            )

    def test_reset_bijection_and_exact_success_probability(self):
        for k, depth in self.PARAMETER_GRID:
            b_count = bath_size(k, depth)
            node_weights = bath_weights(k, depth)
            min_weight = min(node_weights)

            domain = [(age, node) for age in range(k) for node in range(b_count)]
            outputs = [reset_map(age, node, k, b_count) for age, node in domain]

            self.assertEqual(len(set(outputs)), k * b_count)
            self.assertEqual(set(outputs), set(domain))

            blank_inputs = [
                (age, node)
                for (age, node), (out_age, _) in zip(domain, outputs)
                if out_age == 0
            ]
            self.assertEqual(len(blank_inputs), b_count)

            success_prob = reset_success_mass(k, depth)
            expected_formula = Fraction(1) - Fraction((k - 1) * b_count, k) * min_weight
            top_b_mass = top_b_input_mass(k, depth)

            self.assertEqual(success_prob, expected_formula)
            self.assertEqual(success_prob, top_b_mass)

    def test_success_energy_rise_at_most_one_level(self):
        for k, depth in self.PARAMETER_GRID:
            b_count = bath_size(k, depth)
            levels = bath_levels(k, depth)
            rises = []

            for age in range(k):
                for node in range(b_count):
                    out_age, out_node = reset_map(age, node, k, b_count)
                    if out_age == 0:
                        rise = levels[out_node] - levels[node]
                        self.assertLessEqual(rise, 1)
                        if levels[node] < depth:
                            self.assertEqual(rise, 1)
                        else:
                            self.assertEqual((age, node), (k - 1, b_count - 1))
                            self.assertEqual(out_node, 0)
                            self.assertEqual(rise, -depth)
                        rises.append(rise)

            self.assertEqual(len(rises), b_count)
            self.assertLessEqual(max(rises), 1)
            if depth == 0:
                self.assertEqual(max(rises), 0)
            else:
                self.assertEqual(max(rises), 1)

    def test_exhaustive_brute_force_small_d1(self):
        expected = {
            2: (3, Fraction(1, 2), Fraction(5, 8)),
            3: (4, Fraction(1, 3), Fraction(5, 9)),
        }
        for k, (expected_b, expected_rise_0, expected_rise_1) in expected.items():
            depth = 1
            self.assertEqual(bath_size(k, depth), expected_b)

            max_rise_0 = brute_force_max_mass(k, depth, max_rise=0)
            max_rise_1 = brute_force_max_mass(k, depth, max_rise=1)
            reset_prob = reset_success_mass(k, depth)
            top_b = top_b_input_mass(k, depth)

            self.assertEqual(max_rise_0, Fraction(1, k))
            self.assertEqual(max_rise_0, expected_rise_0)
            self.assertLess(max_rise_0, reset_prob)

            self.assertEqual(max_rise_1, expected_rise_1)
            self.assertEqual(max_rise_1, reset_prob)
            self.assertEqual(max_rise_1, top_b)

    def test_exhaustive_brute_force_small_d0(self):
        for k in (2, 3):
            depth = 0
            self.assertEqual(bath_size(k, depth), 1)
            reset_prob = reset_success_mass(k, depth)
            self.assertEqual(brute_force_max_mass(k, depth, max_rise=0), Fraction(1, k))
            self.assertEqual(brute_force_max_mass(k, depth, max_rise=1), reset_prob)
            self.assertEqual(reset_prob, Fraction(1, k))


if __name__ == "__main__":
    unittest.main()
