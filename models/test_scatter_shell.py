"""Exact two-sided scattering controls with only the total budget fixed."""
from fractions import Fraction as F
from itertools import pairwise, product
import unittest

if __package__:
    from .scatter_check import Line, sq
else:
    from scatter_check import Line, sq


def pad(trace):
    """Tick zero is the middle entry. Include both jumps to the zero tails."""
    zero = (F(),) * len(trace[0])
    return (zero, *trace, zero)


def trace_cost(trace):
    jumps = sum(sq(tuple(y - x for x, y in zip(v, w, strict=True)))
                for v, w in pairwise(pad(trace)))
    return F(1, 4) * sum(map(sq, trace)) + F(15, 16) * jumps


def realise(trace, means=(F(), F())):
    """Solve w = (3v + 4u)/5 separately in each direction from tick zero."""
    path = pad(trace)
    mid = len(path) // 2

    def cells(half, mean):
        return [tuple((5*y - 3*x)/4 + mean for x, y in zip(v, w, strict=True))
                for v, w in pairwise(half)]

    line = Line(path[mid], cells(path[mid:], means[0]))
    # undo takes the rightmost outgoing cell first.
    line.outgoing.extend(reversed(cells(path[mid::-1], means[1])))
    return line


def circle(t):
    return (1 - t*t)/(1 + t*t), 2*t/(1 + t*t)


class ScatterShellTests(unittest.TestCase):
    def check_history(self, line, trace, budget):
        path = pad(trace)
        mid = len(path) // 2
        start = line.state()
        self.assertEqual(line.v, path[mid])
        self.assertEqual(line.energy(), budget)
        for go, back, half in ((line.step, line.undo, path[mid+1:]),
                               (line.undo, line.step, path[mid-1::-1])):
            for target in half:
                go()
                self.assertEqual(line.v, target)
                self.assertEqual(line.energy(), budget)
            for _ in half:
                back()
            self.assertEqual(line.state(), start)

    def test_centred_cost(self):
        # All 243 five-tick ternary profiles, including impulses at both edges.
        for values in product((F(-1), F(), F(1)), repeat=5):
            trace = tuple((a, -a) for a in values)
            self.check_history(realise(trace), trace, trace_cost(trace))

    def test_alternating(self):
        # Sign changes increase the required input even at equal visible power.
        level = (F(1, 3), F(-5, 7), F(8, 21))
        flat = (level,) * 17
        alternating = tuple(tuple((-1)**i * x for x in level) for i in range(17))
        for trace in (flat, alternating):
            self.check_history(realise(trace), trace, trace_cost(trace))
        self.assertEqual(trace_cost(alternating) - trace_cost(flat), 60 * sq(level))

    def test_hidden_means(self):
        trace = tuple((x, y, -x-y) for x, y in
                      ((F(-1), F(2)), (F(1, 3), F()), (F(2, 5), F(1, 6)),
                       (F(), F(-1)), (F(1, 4), F(1, 7))))
        # Within each cell, all coordinates get the same shift. The two
        # shifts contribute unit squared mass per coordinate and cell pair.
        profiles = {}
        states = set()
        for t in (F(), F(1, 3), F(1, 2), F(1), F(-2)):
            means = circle(t)
            self.assertEqual(sq(means), 1)
            line = realise(trace, means)
            self.check_history(line, trace, trace_cost(trace) + 9)
            states.add(line.state())
            profiles[t] = tuple(map(sq, (*line.incoming, *line.outgoing)))
        self.assertEqual(len(states), 5)
        # The antipodal pair t=1/2 and −2 shares a power profile.
        self.assertEqual(profiles[F(1, 2)], profiles[F(-2)])
        self.assertEqual(len(set(profiles.values())), 4)


if __name__ == "__main__":
    unittest.main()
