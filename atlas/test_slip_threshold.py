"""Minimax search on midpoint contacts in exact units of 1/36 drag."""
from heapq import heappop, heappush
import unittest

from atlas.test_slip_gate import drag36


def peak36(n, a, b):
    assert a > 0 and b > 0
    start, finish = (2, 0)*n, (0, 2)*n
    base = drag36(start, a, b)
    todo, seen = [(base, start)], set()
    while todo:
        value, x = heappop(todo)
        if x == finish:
            return value-base
        if x in seen:
            continue
        seen.add(x)
        for i in range(len(x)):
            for step in (-1, 1):
                y = x[:i]+(x[i]+2*step,)+x[i+1:]
                if y not in seen:
                    tie = x[:i]+(x[i]+step,)+x[i+1:]
                    heappush(todo, (max(value, drag36(tie, a, b)), y))
    raise AssertionError("disconnected")


class Threshold(unittest.TestCase):
    def test_minimax(self):
        for n in (2, 3, 4, 5, 6):
            for a, b in ((1, 100), (1, 4), (99, 300), (1, 3), (101, 300), (1, 1), (299, 100)):
                with self.subTest(n=n, a=a, b=b):
                    self.assertEqual(peak36(n, a, b), 9*max(0, b-3*a))

    def test_two_site_exception(self):
        self.assertEqual(peak36(1, 1, 4), 0)
