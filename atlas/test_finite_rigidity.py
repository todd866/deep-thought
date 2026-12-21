"""Identify both involutions by independent forward simulation."""
from itertools import product
import unittest

from atlas.test_age_mirror import involutions
from atlas.test_auto_mirror import variants


def observe(tick, emit, z, m):
    out = []
    for _ in range(m):
        out.append(emit[z])
        z = tick[z]
    return "".join(out), z


class FiniteRigidity(unittest.TestCase):
    def test_small_controllers(self):
        examples = set()
        for size in range(1, 5):
            states = range(size)
            maps = list(involutions(tuple(states)))
            for j, k in product(maps, repeat=2):
                tick = [j[k[z]] for z in states]
                for emit in product("AB", repeat=size):
                    if any(emit[k[z]] != emit[z] for z in states):
                        continue
                    stream, _ = observe(tick, emit, 0, 12)
                    for m in range(1, 7):
                        w = stream[:m]
                        if stream[m:2*m] != w:
                            continue
                        required = variants(w)
                        self.assertGreaterEqual(size, len(required))
                        if size != len(required):
                            continue
                        examples.add(size)
                        labels = [observe(tick, emit, z, m) for z in states]
                        self.assertEqual({s for s, _ in labels}, required)
                        for z, (s, end) in enumerate(labels):
                            self.assertEqual(end, z)
                            self.assertEqual(labels[j[z]][0], s[::-1])
                            self.assertEqual(labels[k[z]][0], s[0] + s[:0:-1])
        self.assertEqual(examples, {1, 2, 3, 4})

    def test_reflected_states_outside_observed_cycle(self):
        w = "ABC"
        self.assertEqual(len(variants(w)), 6)
        self.assertEqual(len(variants("AAB")), 3)
        self.assertEqual({w[i:]+w[:i] for i in range(3)} & {"CBA", "BAC", "ACB"}, set())

    def test_extra_states_can_change_prediction(self):
        # Three states, observed AA then B. The size-one model predicts A.
        k = (1, 0, 2)
        # Select J to get the three-cycle 0 -> 1 -> 2 -> 0.
        j = (2, 1, 0)
        tick = [j[k[z]] for z in range(3)]
        self.assertEqual(observe(tick, "AAB", 0, 2), ("AA", 2))
        self.assertEqual(observe(tick, "AAB", 0, 3), ("AAB", 0))
