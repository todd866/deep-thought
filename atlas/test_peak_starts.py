"""Check all starting states by backwards induction over the detector horizon."""
import unittest
from itertools import permutations, product


def machine(n):
    states = {0}
    for _ in range(n):
        states = {2*x for x in states} | {2*x+1 for x in states if x%2 == 0}

    def complete(bit):
        part = {x: 2*x+bit for x in states if 2*x+bit in states}
        part.update(zip(sorted(states-part.keys()), sorted(states-set(part.values()))))
        assert set(part) == set(part.values()) == states
        return part

    return states, complete(0), complete(1)


def ready(n, states, up, down, highs):
    p, d = highs, states-highs
    for _ in range(n):
        p, d = ({x for x in highs if up[x] in p and down[x] in d},
                {x for x in states-highs if up[x] in p})
    return p


class PeakStarts(unittest.TestCase):
    def test_attainment(self):
        a, b = 1, 2
        for n in range(21):
            states, up, down = machine(n)
            self.assertEqual(len(states), a)
            highs = {x for x in states if x%2 == 0}
            self.assertEqual(ready(n, states, up, down, highs), {0})
            a, b = b, a+b

    def test_all_machines(self):
        for size in range(1, 5):
            states = set(range(size))
            for up, down in product(permutations(range(size)), repeat=2):
                for mask in range(1 << size):
                    highs = {x for x in states if mask >> x & 1}
                    for n, fib in enumerate([1, 2, 3, 5]):
                        self.assertLessEqual(fib * len(ready(n, states, up, down, highs)), size)

    def test_only_advance_invariant(self):
        # A point mass at 0 survives advances forever but not a retreat.
        states, up, down = machine(2)
        self.assertEqual(up[0], 0)
        self.assertNotEqual(down[0], 0)
        self.assertIn(0, ready(2, states, up, down, {0, 2}))


if __name__ == '__main__':
    unittest.main()
