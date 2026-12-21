"""Independent minimax search using nine times the original drag."""
import heapq
import unittest


def drag9(z, a, b):
    return sum(a*(1-3*x)**2 + 9*b*(1-x-2*y)**2
               for x, y in zip(z, z[1:]+z[:1]))


def peak(n, a, b, values):
    u = (1, 0)*n
    target = (0, 1)*n
    base = drag9(u, a, b)
    heap = [(0, u)]
    seen = set()
    while heap:
        p, u = heapq.heappop(heap)
        if u in seen:
            continue
        if u == target:
            return p
        seen.add(u)
        for i, x in enumerate(u):
            for y in values:
                if x != y:
                    v = u[:i]+(y,)+u[i+1:]
                    if v not in seen:
                        heapq.heappush(heap, (max(p, drag9(v, a, b)-base), v))
    raise AssertionError("unreachable")


class Switch(unittest.TestCase):
    def test_integer_moves(self):
        for n in range(2, 7):
            for a, b in [(0, 1), (1, 1), (5, 2), (299, 100), (3, 1)]:
                self.assertEqual(peak(n, a, b, range(-2, 4)), 6*(3*b-a))

    def test_two_site_exception(self):
        self.assertEqual(peak(1, 1, 1, range(-2, 4)), 6)
