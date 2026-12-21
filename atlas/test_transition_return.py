"""The fixed-rule obstruction needs common preparation and reversible updates."""
import unittest
from itertools import permutations, product


def orbit(step, start, rule):
    current = start
    seen = set()
    while current not in seen:
        seen.add(current)
        sensor, memory = current
        current = sensor ^ rule, step[sensor][memory]
    return current, seen


class TestTransitionReturn(unittest.TestCase):
    def test_common_ambiguity(self):
        for size in range(1, 5):
            for step in product(permutations(range(size)), repeat=2):
                for start in product(range(2), range(size)):
                    for rule in (0, 1):
                        repeat, states = orbit(step, start, rule)
                        self.assertEqual(repeat, start)
                        self.assertLessEqual(len(states), 2 * size)

    def test_irreversible_overwrite(self):
        # Overwriting the old sample permits exact comparisons after one step.
        step = ((0, 0), (1, 1))
        for rule in (0, 1):
            state = (0, 0)
            for _ in range(20):
                bit, memory = state
                state = bit ^ rule, step[bit][memory]
                self.assertEqual(state[0] ^ state[1], rule)
        self.assertNotEqual(orbit(step, (0, 0), 1)[0], (0, 0))

    def test_prepared_reference(self):
        for rule in (0, 1):
            _, states = orbit(((0, 1), (0, 1)), (0, rule), rule)
            self.assertTrue(all(memory == rule for _, memory in states))
