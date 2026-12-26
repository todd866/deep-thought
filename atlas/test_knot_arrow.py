"""Short exhaustive arrow/direction checks for the scheduled knot display."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
import unittest

from atlas.test_knot_schedule import schedule_machine


machine = lru_cache(maxsize=None)(schedule_machine)


def movie(bits, horizon, memory=0):
    transitions, decoder = machine(horizon)
    shown = []
    for tick, port in enumerate(bits):
        shown.append(decoder[memory])
        if tick + 1 < len(bits):
            memory = transitions[port * 2 + bits[tick + 1]][memory]
    return tuple(shown)


@lru_cache(maxsize=None)
def movies(horizon, updates):
    return Counter(movie((1,) + suffix, horizon)
                   for suffix in product((0, 1), repeat=updates))


def renewal_p(horizon, updates):
    values = [Fraction(0) for _ in range(updates + 1)]
    values[0] = Fraction(1)
    for n in range(1, updates + 1):
        values[n] = sum((
            values[n - d] / (2 ** (d - horizon + 1))
            for d in range(horizon, n + 1)
        ), Fraction(0))
    return values[updates]


class KnotArrowTests(unittest.TestCase):
    def test_fair_matched_tree_with_arbitrary_fixed_background(self):
        from atlas.test_knot_register import root_trace
        # Five fair pivots, one per shell. The rest may be held fixed.
        for background in (set(), {(1,), (2, 0), (3, 0, 1), (2, 1, 0, 2)}):
            traces = Counter()
            for pivots in product((0, 1), repeat=5):
                seed = {()} | background | {(0,) * (i+1) for i, x in enumerate(pivots) if x}
                traces[tuple(root_trace(seed, 5))] += 1
            self.assertEqual(traces, Counter((1,) + w for w in product((0, 1), repeat=5)))

    def test_endpoint_pulse_preimages_and_reversed_movies(self):
        for horizon in range(3, 7):
            for updates in range(1, 12):
                counts = movies(horizon, updates)
                for inner in product((0, 1), repeat=updates-1):
                    pattern = (0,) + inner + (0,)
                    points = [i for i, bit in enumerate(pattern) if not bit]
                    legal = all(b - a >= horizon for a, b in zip(points, points[1:]))
                    self.assertEqual(counts[pattern] > 0, legal)
                for pattern, count in counts.items():
                    pulses = [i for i, bit in enumerate(pattern) if bit == 0]
                    if not pulses or pulses[-1] != updates:
                        continue
                    gaps = [right - left for left, right in zip(pulses, pulses[1:])]
                    if any(gap < horizon for gap in gaps):
                        self.fail((horizon, updates, pattern))
                    k = len(gaps)
                    self.assertEqual(count, 2 ** ((horizon - 1) * k))
                    self.assertEqual(counts[pattern[::-1]], count)

    def test_final_pulse_renewal_probability(self):
        for horizon in range(3, 7):
            for updates in range(12):
                counts = movies(horizon, updates)
                observed = sum(count for word, count in counts.items()
                               if word[-1] == 0)
                self.assertEqual(Fraction(observed, 2 ** updates),
                                 renewal_p(horizon, updates))

    def test_fair_coin_direction_guess(self):
        for horizon in range(3, 7):
            for updates in range(1, 12):
                counts = movies(horizon, updates)
                support = set(counts) | {w[::-1] for w in counts}
                score = sum(max(counts[w], counts[w[::-1]]) for w in support)
                expected = 1 - renewal_p(horizon, updates) / 2
                self.assertEqual(Fraction(score, 2 ** (updates + 1)), expected)

    def test_uniform_active_phase_is_reversal_symmetric(self):
        for horizon in range(3, 7):
            # With incoming port 1, state 2 names idle and state 0
            # names cycle phase zero. Give all active phases equal mass.
            starts = [state for state in range(horizon + 2) if state != 2]
            for length in range(1, 11):
                counts = Counter()
                for start in starts:
                    for suffix in product((0, 1), repeat=length):
                        counts[movie((1,) + suffix, horizon, start)] += 1
                for word, count in counts.items():
                    self.assertEqual(count, counts[word[::-1]])


if __name__ == "__main__":
    unittest.main()
