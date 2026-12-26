"""Small exhaustive cross-check for the scheduled H+2-state knot machine."""

from itertools import combinations, product
import unittest

from atlas.test_knot_window import window_ok


IDLE = 0
WAIT = 1


def _swap(size, left, right):
    permutation = list(range(size))
    permutation[left], permutation[right] = permutation[right], permutation[left]
    return permutation


def schedule_machine(horizon):
    """Return U_ij and D for I, W, and cycle phases 0..H-1."""
    size = horizon + 2
    phase0 = WAIT + 1
    identity = tuple(range(size))
    frames = (identity, _swap(size, IDLE, phase0))
    release = (identity, _swap(size, WAIT, phase0))
    cycle = (IDLE, WAIT) + tuple(range(phase0 + 1, size)) + (phase0,)
    transitions = []
    for i, j in product((0, 1), repeat=2):
        transitions.append(tuple(frames[j][release[j][cycle[frames[i][m]]]]
                                 for m in identity))
    decoder = tuple(0 if state in (IDLE, phase0) else 1
                    for state in range(size))
    return tuple(transitions), decoder


def error_pattern(stream, horizon):
    transitions, decoder = schedule_machine(horizon)
    memory = IDLE
    errors = []
    for tick, port in enumerate(stream):
        errors.append(int(decoder[memory] != stream[0]))
        if tick + 1 < len(stream):
            memory = transitions[port * 2 + stream[tick + 1]][memory]
    return tuple(index for index, error in enumerate(errors) if error)


def reference_patterns(length, horizon):
    """All subsets containing zero whose successive errors are at least H apart."""
    patterns = set()
    for count in range(1, length + 1):
        for tail in combinations(range(1, length), count - 1):
            candidate = (0,) + tail
            if all(right - left >= horizon
                   for left, right in zip(candidate, candidate[1:])):
                patterns.add(candidate)
    return patterns


class KnotScheduleTests(unittest.TestCase):
    def test_all_edges_are_permutations_and_window_safe(self):
        for horizon in range(3, 8):
            transitions, decoder = schedule_machine(horizon)
            self.assertEqual(len(decoder), horizon + 2)
            for transition in transitions:
                self.assertEqual(set(transition), set(range(horizon + 2)))
            self.assertTrue(window_ok(transitions, decoder, horizon))

    def test_ten_bit_streams_realise_exact_reference_error_patterns(self):
        length = 10
        for horizon in range(3, 8):
            realised = {
                error_pattern((1,) + suffix, horizon)
                for suffix in product((0, 1), repeat=length - 1)
            }
            self.assertEqual(realised, reference_patterns(length, horizon))


if __name__ == "__main__":
    unittest.main()
