"""Closed uniform noise balls, sampled at all knots of the actual timing path."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from atlas.test_timing_code import path

WORDS = tuple(product((False, True), repeat=3))


def records(start):
    result = {}
    for word in WORDS:
        trace = {}
        for t in (F(0), F(1, 2), F(1)):
            angles = path(0, start, word, t)
            for k in range(3):
                j = start+2*k+1
                trace[k, t] = (angles[j]-t/3)/2**j
        result[word] = trace
    return result


class TimingNoiseTest(TestCase):
    def test_common_trace_and_closed_boundary(self):
        for start in (0, 2):
            traces = records(start)
            peaks = [F(1, 2**(start+2*k+5)) for k in range(3)]
            for u, v in product(WORDS, repeat=2):
                distance = max(abs(x-traces[v][i]) for i, x in traces[u].items())
                for r in (p*f for p in peaks for f in (F(3, 4), 1, F(5, 4))):
                    shared = all(abs((x if peaks[k] > r else 0)-traces[v][k, t]) <= r
                                 for (k, t), x in traces[u].items())
                    self.assertEqual(shared, distance <= 2*r)
                    self.assertEqual(shared, all(u[k] == v[k] for k in range(3)
                                                 if peaks[k] > r))

    def test_factor_four(self):
        traces = records(0)
        for trace in traces.values():
            for n in range(4):
                r = F(1, 32*4**n)
                self.assertEqual(sum(abs(x) > r for x in trace.values()), n)
