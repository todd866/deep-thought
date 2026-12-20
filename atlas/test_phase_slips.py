"""Exact turns for the serial route from the aligned bank to one third."""
from fractions import Fraction as F
from unittest import TestCase


def cut(j):
    return 1-F(1, 2**j)


def ramp(j, t):
    return max(0, min(1, (t-cut(j))/(cut(j+1)-cut(j))))


def route(n, t, depth):
    shifts = [F(2*4**max(n, j), 3) for j in range(depth+1)]
    s = ramp(0, t)*shifts[0]
    phases = [s/2 % 1]
    for j in range(1, depth+1):
        s += ramp(j, t)*(shifts[j]-shifts[j-1])
        phases.append(s/(2*4**j) % 1)
    return phases


def errors(phases):
    return {j: d for j, (a, b) in enumerate(zip(phases, phases[1:]))
            if (d := (a-4*b) % 1)}


class PhaseSlipsTest(TestCase):
    def test_endpoints_and_boundaries(self):
        for n in (0, 4, 12):
            self.assertEqual(route(n, 0, 30), [0]*31)
            self.assertEqual(route(n, 1, 30), [F(1, 3)]*31)
            for j in range(30):
                self.assertEqual(errors(route(n, cut(j), 30)), {})

    def test_exact_serial_half_turns(self):
        for n in (0, 7, 29):
            for j in (0, 6, 7, 29, 50, 120):
                t = (cut(j+1)+cut(j+2))/2
                e = errors(route(n, t, j+5))
                self.assertEqual(e, {j: F(1, 2)} if j >= n else {})
                if e:
                    self.assertLessEqual(2*F(1, 2**j), 2*F(1, 2**n))
                    self.assertLess(1-t, F(1, 2**j))

    def test_simultaneous_half_turns_are_also_possible(self):
        self.assertEqual(errors([F(1, 6)]*21), {j: F(1, 2) for j in range(20)})
