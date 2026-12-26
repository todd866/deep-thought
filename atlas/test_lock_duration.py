"""Construct the synchroniser and enumerate all smaller tiny permutations."""
from itertools import permutations, product
import unittest


def budget(q, k, t, b):
    return b + ((q-k)*b*t+k-1)//k


def build(q, k, t, b):
    h = budget(q, k, t, b)
    states = list(product(range(q), range(h)))
    step = {s: s for s in states}
    spare = iter(product(range(k), range(b, h)))
    for start in product(range(k, q), range(b)):
        path = [start] + [next(spare) for _ in range(t)]
        for x, y in zip(path, path[1:]+path[:1]):
            step[x] = y
    return step


def works(step, q, k, t, b):
    for s in product(range(q), range(b)):
        for _ in range(t):
            s = step[s]
            if s[0] >= k:
                return False
    return True


class Duration(unittest.TestCase):
    def test_attainment(self):
        for q in range(1, 10):
            for k, t, b in product(range(1, q+1), range(1, 8), range(1, 5)):
                step = build(q, k, t, b)
                self.assertEqual(set(step.values()), set(step))
                self.assertEqual(len(step), q*budget(q, k, t, b))
                self.assertTrue(works(step, q, k, t, b))
                if k < q:
                    self.assertFalse(works(step, q, k, t+1, b))

    def test_all_tiny_permutations(self):
        for q, k, t, b in [(2,1,2,1), (2,1,3,1), (3,2,3,1), (2,1,1,2)]:
            for h in range(b, budget(q, k, t, b)):
                states = list(product(range(q), range(h)))
                for images in permutations(states):
                    self.assertFalse(works(dict(zip(states, images)), q, k, t, b))

    def test_moving_clocks(self):
        q, k, t, b = 5, 1, 8, 2
        step = build(q, k, t, b)
        def move(x, y, z):
            off, mem = step[(y-x) % q, z]
            return (x+1) % q, (x+1+off) % q, mem
        states = list(product(range(q), range(q), range(budget(q,k,t,b))))
        self.assertEqual({move(*s) for s in states}, set(states))
        for s in product(range(q), range(q), range(b)):
            for _ in range(t):
                s = move(*s)
                self.assertEqual(s[0], s[1])


if __name__ == '__main__':
    unittest.main()
