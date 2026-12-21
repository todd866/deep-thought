"""Cross-check by measuring costs, without using the local field formula."""
from itertools import permutations, product
from collections import Counter
from math import factorial
import unittest


def drag(z):
    t = [(1-3*k)*(-1)**i for i, k in enumerate(z)]
    return sum(3*x*x+(x-2*y)**2 for x, y in zip(t, t[1:]+t[:1]))


def sweep(order):
    n = len(order)
    z = [1]*n
    for i in order:
        if z[i-1]+z[(i+1) % n]:
            z[i] = 0
    return tuple(z)


class SlipRelax(unittest.TestCase):
    def test_no_trap(self):
        for z in product(range(-3, 4), repeat=4):
            value = drag(z)
            lower = False
            for i, x in enumerate(z):
                for d in [-1, 1]:
                    w = z[:i]+(x+d,)+z[i+1:]
                    field = 4*x+z[i-1]+z[(i+1) % 4]
                    self.assertEqual(drag(w)-value, 36*d*(field-2+2*d))
                    lower |= drag(w) < value
            self.assertEqual(not lower, value == 48)

    def test_schedules(self):
        for n in (4, 6, 8):
            counts = Counter()
            for order in permutations(range(n)):
                z = sweep(order)
                ranks = [order.index(i) for i in range(n)]
                peaks = tuple(int(ranks[i-1] < t > ranks[(i+1) % n])
                              for i, t in enumerate(ranks))
                self.assertEqual(z, peaks)
                counts[z] += 1
            self.assertEqual(set(counts), {z for z in product(range(2), repeat=n)
                                           if any(z) and drag(z) == 12*n})
            self.assertEqual(3*sum(sum(z)*k for z, k in counts.items()), n*factorial(n))
            self.assertEqual((len(counts), min(counts.values()), max(counts.values())),
                             {4: (6, 4, 4), 6: (17, 16, 80), 8: (46, 64, 1792)}[n])
