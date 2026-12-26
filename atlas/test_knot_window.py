"""Finite-state checks for the sharp one-error knot window.

The memory is updated by the old and new port readings.  ``D(memory)`` is the guess of
the first (hidden) port, so the tests quantify over arbitrary later streams.
"""

from collections import deque
from itertools import permutations, product
import unittest

from atlas.test_knot_register import root_trace


def window_ok(transitions, decoder, horizon):
    """Check every input stream by reachability of the finite error graph."""
    # Before the first reading there is no target bit or error history.
    todo = deque()
    seen = set()
    for first in (0, 1):
        error = int(decoder[0] != first)
        state = (first, 0, first, (error,))
        todo.append(state)
        seen.add(state)
    while todo:
        port, memory, target, errors = todo.popleft()
        for new_port in (0, 1):
            new_memory = transitions[port * 2 + new_port][memory]
            error = int(decoder[new_memory] != target)
            new_errors = (errors + (error,))[-horizon:]
            if sum(new_errors) > 1:
                return False
            state = (new_port, new_memory, target, new_errors)
            if state not in seen:
                seen.add(state)
                todo.append(state)
    return True


def equality_machine(horizon):
    """The H+1-state cycle, with port-dependent 0/1 coordinate swap."""
    size = horizon + 1
    cycle = tuple([0] + list(range(2, size)) + [1])
    swap = (1, 0) + tuple(range(2, size))

    # U_old,new = S_new o C o S_old.
    transitions = tuple(
        tuple(s_new[cycle[s_old[i]]] for i in range(size))
        for s_old in (tuple(range(size)), swap)
        for s_new in (tuple(range(size)), swap)
    )
    return transitions, tuple(0 if i < 2 else 1 for i in range(size))


def trace_machine(stream, horizon):
    """Run the coordinate construction on a concrete stream."""
    size = horizon + 1
    cycle = [0] + list(range(2, size)) + [1]
    swap = [1, 0] + list(range(2, size))
    memory = 0
    guesses = []
    for t, port in enumerate(stream):
        guesses.append(int(memory >= 2))
        if t + 1 < len(stream):
            old = swap if port else list(range(size))
            new = swap if stream[t + 1] else list(range(size))
            memory = new[cycle[old[memory]]]
    return guesses


class KnotWindowTests(unittest.TestCase):
    def test_record_knot_trajectories_and_arbitrary_streams(self):
        # Root traces provide actual short tree trajectories, including both
        # initial branches.  The machine guesses the root's first reading.
        for horizon in (3, 4, 5, 7):
            for depth in range(5):
                # The physical tree cone grows exponentially; five steps
                # are enough to exercise both the pulse and its return.
                stream = root_trace({(0,) * depth}, 5)
                guesses = trace_machine(stream, horizon)
                self.assertEqual([a != stream[0] for a in guesses],
                                 [bool(stream[0]) and t % horizon == 0
                                  for t in range(len(stream))])
            for bits in product((0, 1), repeat=10):
                guesses = trace_machine(bits, horizon)
                errors = [guess != bits[0] for guess in guesses]
                for start in range(len(errors) - horizon + 1):
                    self.assertLessEqual(sum(errors[start:start + horizon]), 1)

    def test_equality_machine_has_exact_h_plus_one_states(self):
        for horizon in (3, 4, 6):
            transitions, decoder = equality_machine(horizon)
            self.assertEqual(len(decoder), horizon + 1)
            # The coordinate construction is permutation-valued on every edge.
            for transition in transitions:
                self.assertEqual(set(transition), set(range(horizon + 1)))
            self.assertTrue(window_ok(transitions, decoder, horizon))

            for first in (0, 1):
                stream = (first,) + tuple((i * 7 + 1) & 1 for i in range(1, 4 * horizon + 2))
                guesses = trace_machine(stream, horizon)
                expected = [int(first == 1 and t % horizon == 0)
                            for t in range(len(stream))]
                self.assertEqual([guess != first for guess in guesses], expected)

    def test_three_states_cannot_guarantee_h_three(self):
        # Exhaust all four edge permutations and all decoders.  The graph check
        # quantifies over infinite streams, rather than a chosen finite prefix.
        perms = tuple(permutations(range(3)))
        survivors = []
        for transitions in product(perms, repeat=4):
            for decoder in product((0, 1), repeat=3):
                if window_ok(transitions, decoder, 3):
                    survivors.append((transitions, decoder))
        self.assertEqual(survivors, [])


    def test_all_optimal_four_state_readers(self):
        # Constant and once-changing streams rule out bad edges cheaply.
        # The full graph check still decides every surviving candidate.
        perms = tuple(permutations(range(4)))
        def repeat_ok(loop, state, target):
            recent = ()
            for _ in range(7):
                recent = (recent + (decoder[state] != target,))[-3:]
                if sum(recent) > 1:
                    return False
                state = loop[state]
            return True
        found = set()
        for decoder in product((0, 1), repeat=4):
            zeros = [p for p in perms if repeat_ok(p, 0, 0)]
            ones = [p for p in perms if repeat_ok(p, 0, 1)]
            for p, q in product(zeros, ones):
                left = [e for e in perms if repeat_ok(q, e[0], 0)]
                right = [e for e in perms if repeat_ok(p, e[0], 1)]
                for a, b in product(left, right):
                    edges = p, a, b, q
                    if window_ok(edges, decoder, 3):
                        found.add((edges, decoder))
        # Independent enumeration of all port-specific renamings of
        # one fixed point and one 3-cycle. Retain only those with the
        # same standalone decoder and the required common blank.
        expected = set()
        for fav in (0, 1):
            for second in (1, 2, 3):
                rest = sorted({1, 2, 3} - {second})
                decoder = tuple(fav if m in (0, second) else 1-fav for m in range(4))
                for x, y in product(permutations(rest), repeat=2):
                    frame = [(0, second) + x, (second, 0) + y]
                    if fav:
                        frame.reverse()
                    cycle = (0, 2, 3, 1)
                    edges = tuple(tuple(new[cycle[old.index(m)]] for m in range(4))
                                  for old in frame for new in frame)
                    expected.add((edges, decoder))
        self.assertEqual(len(expected), 24)
        self.assertEqual(found, expected)


if __name__ == "__main__":
    unittest.main()
