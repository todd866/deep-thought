"""Exhaustive checks for the reversible clipped-ramp sync-counter reader."""
from collections import defaultdict
import unittest


def clipped_signal(phase, n, w):
    return min(n - w + 1, max(0, phase - w + 1))


def decode_phase(count, sym, n, w):
    top = n - w + 1
    if sym == 0:
        return w - 1 - count
    if sym == top:
        return n + count
    return sym + w - 1


def step_reader(state, sym, n, w, keep_age=True):
    if state[0] == "blank":
        _, j, count = state
        if j < w - 1:
            return ("blank", j + 1, count + int(sym == n - w + 1))
        phase = decode_phase(count, sym, n, w)
        return ("live", 0, phase) if keep_age else ("live", phase)
    length = n + w
    if keep_age:
        _, age, phase = state
        return ("live", age + 1, (phase + 1) % length)
    _, phase = state
    return ("live", (phase + 1) % length)


def simulate_reader(n, w, k, keep_age=True):
    length = n + w
    top = n - w + 1
    visited = set()
    forward = defaultdict(set)
    backward = defaultdict(set)
    readings_ok = True

    for p0 in range(length):
        state = ("blank", 0, 0)
        visited.add(state)
        top_count = 0
        for step in range(w + k - 1):
            phase = (p0 + step) % length
            sym = clipped_signal(phase, n, w)
            next_state = step_reader(state, sym, n, w, keep_age=keep_age)
            forward[(sym, state)].add(next_state)
            backward[(sym, next_state)].add(state)
            visited.add(next_state)
            if step < w - 1:
                top_count += int(sym == top)
                if next_state != ("blank", step + 1, top_count):
                    readings_ok = False
            else:
                age = step - (w - 1)
                expected = ("live", age, phase) if keep_age else ("live", phase)
                if next_state != expected or clipped_signal(next_state[-1], n, w) != sym:
                    readings_ok = False
            state = next_state

    return visited, forward, backward, readings_ok


class SyncCounterTest(unittest.TestCase):
    def test_reversible_sync_counter_grid(self):
        for w in range(1, 8):
            for n in range(w + 1, w + 11):
                length = n + w
                blank_states = {
                    ("blank", j, c)
                    for j in range(w)
                    for c in range(j + 1)
                }
                for k in range(1, 6):
                    live_states = {
                        ("live", a, i)
                        for a in range(k)
                        for i in range(length)
                    }
                    expected_states = blank_states | live_states
                    expected_count = w * (w + 1) // 2 + k * length
                    self.assertEqual(len(expected_states), expected_count)

                    visited, forward, backward, readings_ok = simulate_reader(
                        n, w, k, keep_age=True
                    )
                    self.assertTrue(readings_ok)
                    self.assertEqual(visited, expected_states)
                    self.assertEqual(len(visited), expected_count)
                    self.assertTrue(
                        all(len(targets) == 1 for targets in forward.values())
                    )
                    self.assertTrue(
                        all(len(sources) == 1 for sources in backward.values())
                    )

    def test_dropping_age_causes_collisions(self):
        for w in range(1, 8):
            for n in range(w + 1, w + 11):
                length = n + w
                for k in range(2, 6):
                    _, forward, backward, readings_ok = simulate_reader(
                        n, w, k, keep_age=False
                    )
                    self.assertTrue(readings_ok)
                    self.assertTrue(
                        all(len(targets) == 1 for targets in forward.values())
                    )
                    collisions = {
                        key: sources
                        for key, sources in backward.items()
                        if len(sources) > 1
                    }
                    self.assertEqual(len(collisions), length)
                    for phase in range(length):
                        key = (clipped_signal(phase, n, w), ("live", phase))
                        self.assertIn(key, collisions)
                        sources = collisions[key]
                        self.assertEqual(len(sources), 2)
                        self.assertIn(("live", (phase - 1) % length), sources)
                        self.assertTrue(
                            any(src[0] == "blank" and src[1] == w - 1 for src in sources)
                        )


if __name__ == "__main__":
    unittest.main()
