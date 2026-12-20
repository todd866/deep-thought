"""Exact arithmetic for fixed-length mixed relay costs."""
from unittest import TestCase


def bounds(n):
    low = 1
    for r in range(n + 1):
        yield 3**(n-r)*low
        low = (5*low+1)//2


def bits(count):
    return (count-1).bit_length()


class MixedRelay(TestCase):
    def test_thresholds(self):
        for n, budget, required in [(9, 13, 7), (1024, 1366, 979)]:
            costs = list(map(bits, bounds(n)))
            self.assertGreater(min(costs[:required]), budget)
            self.assertLessEqual(max(costs[required:]), budget)
            # A necessary link count need not be sufficient.
            upper = 20**3 if n == 9 else 3*n*((5**n+2**n-1)//2**n)
            self.assertLessEqual(bits(upper), budget)

    def test_mixed(self):
        for n in range(1, 129):
            prev = base = 3**n
            for r, count in enumerate(bounds(n)):
                self.assertLessEqual(count, prev)
                self.assertGreaterEqual(count * 6**r, base * 5**r)
                saved = bits(base)-bits(count)
                if saved:
                    self.assertLess(2**(saved-1)*5**r, 6**r)
                self.assertGreaterEqual(2*n+r+bits(count), 2*n+bits(base))
                prev = count
