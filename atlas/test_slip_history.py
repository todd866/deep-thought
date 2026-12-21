"""Independent finite checks of asynchronous traces and silent runs."""
from itertools import groupby, permutations, product
from unittest import TestCase


def quiet(steps):
    return max((len(list(g)) for b, g in groupby(steps) if b == 0), default=0)


def asynchronous(n, order):
    # Event 0 is the only changed input. Each update reads the last events
    # at three adjacent sites. No simultaneous rounds.
    last = list(range(n))
    loc = list(range(n))
    parents = [()] * n
    value = [1] + [0]*(n-1)
    for j in order:
        incoming = tuple(last[k % n] for k in (j-1, j, j+1))
        last[j] = len(loc)
        loc.append(j)
        parents.append(incoming)
        value.append(sum(value[k] for k in incoming))
    for j, e in enumerate(last):
        if not value[e]:
            continue
        path = [e]
        while path[-1]:
            path.append(next(k for k in parents[path[-1]] if value[k]))
        yield j, tuple(loc[k] for k in reversed(path))


class History(TestCase):
    def test_all_schedules(self):
        for order in permutations(range(6)):
            traces = list(asynchronous(6, order))
            depth = max(len(path)-1 for _, path in traces)
            self.assertLessEqual(len(traces), 2*depth+1)
            for j, path in traces:
                self.assertEqual((path[0], path[-1]), (0, j))
                self.assertLessEqual(min(j, 6-j), len(path)-1)
                self.assertTrue(all((y-x) % 6 in (0, 1, 5) for x, y in zip(path, path[1:])))

    def test_records(self):
        for d in range(10):
            best = {}
            for steps in product((0, 1, 2), repeat=d):
                r, k = sum(steps), quiet(steps)
                self.assertLessEqual(d+1, (r+1)*(k+1))
                best[r] = min(k, best.get(r, d))
            for r in range(d+1):
                self.assertEqual(best[r], d//(r+1))

    def test_hundred(self):
        self.assertEqual(quiet(([0]*24+[1])*3+[0]*25), 25)
