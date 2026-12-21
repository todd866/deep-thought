"""Enumerate link matchings after naming the site pairs (0,1), (2,3), ..."""
from itertools import permutations
import unittest


def matchings(xs):
    if not xs:
        yield {}
        return
    x = xs[0]
    for y in xs[1:]:
        for rest in matchings(tuple(z for z in xs[1:] if z != y)):
            yield {**rest, x: y, y: x}


def possible(step, starts, lifetime):
    labels = {x//2: None for x in starts}
    ages = {}
    for a, x in enumerate(starts):
        for i in range(1, lifetime+1):
            x = step[x]
            if labels.setdefault(x//2, a) != a:
                return False
            # Age consistency is a conclusion, never a filter on feasibility.
            if ages.setdefault(x//2, i) != i:
                raise AssertionError((step, starts, lifetime, x, i))
    return True


class PortPairs(unittest.TestCase):
    def test_all_links(self):
        cases = [(1, 1), (1, 2), (1, 4), (2, 1), (2, 2), (3, 1)]
        least = {}
        for sites in range(1, 6):
            ports = range(2*sites)
            for links in matchings(tuple(ports)):
                step = [links[i ^ 1] for i in ports]
                for x in ports:
                    y = x
                    for _ in ports:
                        self.assertNotEqual(y, x ^ 1)
                        y = step[y]
                for m, n in cases:
                    if (m, n) in least:
                        continue
                    for starts in permutations(ports, m):
                        if possible(step, starts, n):
                            least[m, n] = sites
        self.assertEqual(least, {(m, n): m*n + (m+1)//2 for m, n in cases})

    def test_merged_labels(self):
        # A three-site ring. Leave the blank in opposite directions.
        links = [5, 2, 1, 4, 3, 0]
        step = [links[i ^ 1] for i in range(6)]
        self.assertFalse(possible(step, (0, 1), 2))
        display = [None, "A", "A"]
        paths = [[step[x]//2, step[step[x]]//2] for x in (0, 1)]
        self.assertEqual(paths, [[1, 2], [2, 1]])
        self.assertEqual([[display[i] for i in path] for path in paths],
                         [["A", "A"], ["A", "A"]])
