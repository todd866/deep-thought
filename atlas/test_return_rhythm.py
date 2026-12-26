"""Independent finite cyclic checks, with phases in units of 1/m turn."""
from itertools import product
from math import gcd
import unittest


def closure(m, moves):
    seen = {(0, 0)}
    queue = [(0, 0)]
    for n, phase in queue:
        for k, b in moves:
            pair = ((n+k) % m, (phase+b) % m)
            if pair not in seen:
                seen.add(pair)
                queue.append(pair)
    return seen


class ReturnRhythm(unittest.TestCase):
    def test_two_three(self):
        # An integer count multiple of m can be removed without changing
        # phase by repeating the (3 minus 2) loop m times in reverse.
        for m in range(2, 13):
            for a, b in product(range(m), repeat=2):
                paths = closure(m, [(2, a), (3, b), (-2, -a), (-3, -b)])
                step = (b-a) % m
                residual = gcd(m, 3*a-2*b)
                expected = {(k, (k*step+r) % m)
                            for k in range(m) for r in range(0, m, residual)}
                self.assertEqual(paths, expected)
                self.assertEqual(len(paths) == m, (3*a-2*b) % m == 0)

    def test_potential(self):
        # Two reference states. Edges are (source, destination, count).
        edges = [(0, 1, 0), (1, 0, 1), (1, 1, 2)]
        for m in range(2, 8):
            for labels in product(range(m), repeat=3):
                a, b, c = labels
                step = (a+b) % m
                fits = any(all((k*step + (y-x)*f - value) % m == 0
                               for (x, y, k), value in zip(edges, labels))
                           for f in range(m))
                self.assertEqual(fits, (c-2*step) % m == 0)

    def test_silent_detour(self):
        # Same arbitrary prefix, then an uncounted half-turn before next hit.
        def trace(path):
            phase = 0
            out = []
            for k, b in path:
                phase = (phase+b) % 2
                if k:
                    out.append((-1)**phase)
            return out

        for n in range(1, 101):
            start = [(1, 0)]*n
            left = trace(start+[(1, 0)])
            right = trace(start+[(0, 1), (1, 0)])
            self.assertEqual(left[:-1], right[:-1])
            self.assertNotEqual(left[-1], right[-1])


if __name__ == '__main__':
    unittest.main()
