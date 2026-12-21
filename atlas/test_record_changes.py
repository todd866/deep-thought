"""Event-only registration, compared with explicitly clocked trajectories."""
from itertools import groupby, product
import unittest


def sequence(start, durations):
    states = [start]
    for t in range(max(durations)+1):
        states.append(tuple(a if t >= d else 0 for a, d in zip(start, durations)))
    return tuple(value for value, _ in groupby(states))


def writer(words, deadlines):
    zero = (0,)*len(deadlines)
    edges = {}
    for a in words:
        v = zero
        active = sorted({d for d, x in zip(deadlines, a) if x})
        for d in active:
            after = tuple(x if t <= d else 0 for x, t in zip(a, deadlines))
            edges[a, v] = after
            v = after
        edges[a, a] = zero

    def swap(v, tag):
        return zero if tag == v else v if tag == zero else tag

    def step(v, h):
        a = swap(v, h)
        new = edges.get((a, v), v)
        return new, swap(new, a)
    return step


class Changes(unittest.TestCase):
    def test_permutation(self):
        for n, m in ((1, 2), (2, 3), (3, 2), (4, 2)):
            words = list(product(range(m), repeat=n))
            zero = words[0]
            states = set(product(words, repeat=2))
            for d in product(range(1, 5), repeat=n):
                step = writer(words, d)
                self.assertEqual({step(*x) for x in states}, states)
                self.assertEqual(len({step(a, zero)[1] for a in words}), len(words))
                for a in words:
                    x = a, zero
                    self.assertEqual(step(*x)[0], zero)
                    for expected in sequence(a, d)[1:]:
                        x = step(*x)
                        self.assertEqual(x[0], expected)
                    self.assertEqual(x, (a, zero))

    def test_weak_order(self):
        table = {}
        inverse = {}
        for d in product(range(1, 6), repeat=4):
            order = tuple(a <= b for a in d for b in d)
            observed = frozenset(sequence((1,)*4, d))
            self.assertEqual(table.setdefault(order, observed), observed)
            self.assertEqual(inverse.setdefault(observed, order), order)
        self.assertEqual(len(table), 75)

    def test_matching_start_hides_release(self):
        self.assertEqual(sequence((0, 1), (1, 2)), sequence((0, 1), (3, 2)))
        self.assertNotEqual(sequence((1, 1), (1, 2)), sequence((1, 1), (3, 2)))
