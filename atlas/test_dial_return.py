"""Finite-horizon reversible implementation and independent recurrence checks."""
from itertools import permutations, product
import unittest


def machine(words, horizon):
    # Disjoint prefix layers. Complete each partial injection to a permutation.
    nodes = {w[:i] for w in words for i in range(horizon+1)}
    actions = {}
    for a in set().union(*words):
        f = {w[:-1]: w for w in nodes if w and w[-1] == a}
        missing = sorted(nodes - f.keys())
        unused = sorted(nodes - set(f.values()))
        f.update(zip(missing, unused, strict=True))
        assert set(f.values()) == nodes and set(f) == nodes
        actions[a] = f
    return actions, len(nodes)


def answer(a, b):
    if a[0] == a[1] or b[0] != b[1]:
        return 0
    return 1 if a[0] == b[0] else -1


def records(n, m, d, horizon):
    readings = [(i < n, (i-m) % (2*n) < n) for i in range(2*n)]
    return {tuple(readings[(x+t*s*d) % (2*n)] for t in range(horizon+1))
            for s in (-1, 1) for x in range(2*n)}


class Reversible(unittest.TestCase):
    def test_prefix(self):
        for n in range(3, 9):
            for m in range(1, n//2+1):
                for d in range(m+1, n):
                    for h in (1, n, 4*n):
                        words = records(n, m, d, h)
                        actions, size = machine(words, h)
                        self.assertLessEqual(size, 1+4*n*h)
                        for w in words:
                            state = ()
                            for t in range(1, h+1):
                                state = actions[w[t-1]][state]
                                self.assertEqual(answer(state[-1], w[t]), answer(w[t-1], w[t]))

    def test_blank_collision(self):
        # All four symbol permutations with 1, 2 or 3 states, all phase starts.
        for k in range(1, 4):
            words = records(3, 1, 2, 6*k)
            symbols = sorted(set().union(*words))
            for updates in product(permutations(range(k)), repeat=len(symbols)):
                actions = dict(zip(symbols, updates))
                required = set()
                for w in words:
                    state = 0
                    for t, a in enumerate(w[:-1], 1):
                        state = actions[a][state]
                        if t % 6 == 0 and state == 0:
                            if all(w[t]):
                                required.add(answer(w[t-1], w[t]))
                            break
                    else:
                        self.fail("no blank return")
                self.assertEqual(required, {-1, 0, 1})


if __name__ == '__main__':
    unittest.main()
