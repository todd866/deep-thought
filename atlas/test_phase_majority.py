"""Exact checks for cyclic integer-phase majority voting under bounded phase noise."""
from itertools import product
import unittest


def majority(votes):
    return int(2 * sum(votes) > len(votes))


def noisy_phase_sets(weights, length, radius):
    """Return (no_phases, yes_phases) reachable mod length under noise in [-radius, radius]."""
    n = len(weights)
    no_phases = set()
    yes_phases = set()
    for votes in product((0, 1), repeat=n):
        base = sum(w for v, w in zip(votes, weights) if v) % length
        target = yes_phases if 2 * sum(votes) > n else no_phases
        for noise in range(-radius, radius + 1):
            target.add((base + noise) % length)
    return no_phases, yes_phases


def equal_weight_phase_sets(n, weight, length, radius):
    """Return (no_phases, yes_phases) for n equal site weights on Z/lengthZ."""
    no_phases = set()
    yes_phases = set()
    for k in range(n + 1):
        base = (k * weight) % length
        target = yes_phases if 2 * k > n else no_phases
        for noise in range(-radius, radius + 1):
            target.add((base + noise) % length)
    return no_phases, yes_phases


def decode_tight_majority(phase, n, radius):
    """Decode majority on Z/((n+1)(2r+1))Z with all weights equal to 2r+1."""
    step = 2 * radius + 1
    low = ((n + 1) // 2) * step - radius
    high = n * step + radius
    return int(low <= phase <= high)


class PhaseMajorityTest(unittest.TestCase):
    def test_tight_uniform_length_for_odd_n_and_noise_radii(self):
        for n in (1, 3, 5, 9):
            for r in (0, 1, 2):
                with self.subTest(n=n, r=r):
                    step = 2 * r + 1
                    length = (n + 1) * step
                    weights = (step,) * n

                    no_phases, yes_phases = noisy_phase_sets(weights, length, r)
                    self.assertTrue(no_phases.isdisjoint(yes_phases))
                    self.assertEqual(no_phases | yes_phases, set(range(length)))
                    self.assertEqual(len(no_phases), length // 2)
                    self.assertEqual(len(yes_phases), length // 2)

                    for votes in product((0, 1), repeat=n):
                        want = majority(votes)
                        base = (sum(votes) * step) % length
                        for noise in range(-r, r + 1):
                            obs = (base + noise) % length
                            self.assertEqual(decode_tight_majority(obs, n, r), want)

                    # Tightness: at L - 1 with weight 2r+1, all-yes (+r) meets all-no (-r).
                    short = length - 1
                    self.assertEqual((n * step + r) % short, (-r) % short)
                    short_no, short_yes = equal_weight_phase_sets(n, step, short, r)
                    self.assertIn((-r) % short, short_no & short_yes)

                    # No equal weight avoids collisions at any smaller cyclic length.
                    for smaller in range(1, length):
                        for w in range(smaller):
                            s_no, s_yes = equal_weight_phase_sets(n, w, smaller, r)
                            self.assertTrue(s_no & s_yes)

    def test_n3_unequal_weights_collide_for_all_smaller_lengths(self):
        n = 3
        for r in (0, 1):
            tight = (n + 1) * (2 * r + 1)
            for length in range(1, tight):
                with self.subTest(r=r, length=length):
                    for weights in product(range(length), repeat=n):
                        no_phases, yes_phases = noisy_phase_sets(weights, length, r)
                        self.assertTrue(
                            no_phases & yes_phases,
                            f"unexpected separation at r={r}, L={length}, w={weights}",
                        )

            # At the tight length itself, only uniform +-(2r+1) mod L separate decisions.
            with self.subTest(r=r, length=tight):
                step = 2 * r + 1
                valid = set()
                for weights in product(range(tight), repeat=n):
                    no_phases, yes_phases = noisy_phase_sets(weights, tight, r)
                    if no_phases.isdisjoint(yes_phases):
                        valid.add(weights)
                self.assertEqual(
                    valid,
                    {(step,) * n, ((tight - step) % tight,) * n},
                )

    def test_n9_five_four_example_survives_at_l30_and_fails_at_l29(self):
        n, r, step, length = 9, 1, 3, 30
        weights = (step,) * n

        # Top-left 2x2 errors on the 3x3 triangle grid (TRIANGLE_VOTE.md):
        # 5 votes right vs 4 wrong; row-first majority flips the bit, total majority keeps it.
        grids = {
            1: ((0, 0, 1), (0, 0, 1), (1, 1, 1)),
            0: ((1, 1, 0), (1, 1, 0), (0, 0, 0)),
        }
        observed = {}
        for bit, grid in grids.items():
            row_decisions = [majority(row) for row in grid]
            self.assertEqual(majority(row_decisions), bit ^ 1)

            votes = tuple(v for row in grid for v in row)
            self.assertEqual(votes.count(bit), 5)
            self.assertEqual(votes.count(bit ^ 1), 4)
            self.assertEqual(majority(votes), bit)

            base = sum(w for v, w in zip(votes, weights) if v) % length
            phases = {(base + noise) % length for noise in range(-r, r + 1)}
            observed[bit] = phases
            for obs in phases:
                self.assertEqual(decode_tight_majority(obs, n, r), bit)

        self.assertEqual(observed[0], {11, 12, 13})
        self.assertEqual(observed[1], {14, 15, 16})
        self.assertTrue(observed[0].isdisjoint(observed[1]))

        # Uncorrupted grids (all-0 and all-1) also decode cleanly at L=30.
        for bit in (0, 1):
            base = (n * step) % length if bit else 0
            for noise in range(-r, r + 1):
                self.assertEqual(
                    decode_tight_majority((base + noise) % length, n, r), bit
                )

        # One less phase (L=29) fails: all-yes (+1) wraps onto all-no (-1) at phase 28,
        # and no equal weight avoids opposite-majority collisions.
        short = length - 1
        self.assertEqual((n * step + r) % short, 28)
        self.assertEqual((0 - r) % short, 28)
        short_no, short_yes = equal_weight_phase_sets(n, step, short, r)
        self.assertEqual(short_no & short_yes, {28})

        for w in range(short):
            s_no, s_yes = equal_weight_phase_sets(n, w, short, r)
            self.assertTrue(s_no & s_yes)


if __name__ == "__main__":
    unittest.main()
