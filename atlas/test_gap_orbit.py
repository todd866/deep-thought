"""Construct a single orbit label by an Euler tour. No external packages."""
import unittest


def linear(n):
    if n == 0:
        yield ""
        return
    for w in linear(n-1):
        yield w + "1"
        if not w.endswith("0"):
            yield w + "0"


def ring(m):
    """Each arc is a cyclically admissible string of m+1 bits."""
    graph = {w: [w[1:] + b for b in "01"
                 if b == "1" or w[0] == w[-1] == "1"] for w in linear(m)}
    stack = ["1" * m]
    back = []
    while stack:
        nxt = graph[stack[-1]]
        if nxt:
            stack.append(nxt.pop())
        else:
            back.append(stack.pop())
    return "".join(w[0] for w in reversed(back[1:]))


def schedules(m):
    if m == 0:
        yield "1"
    if m >= 1:
        for w in schedules(m-1):
            yield "1" + w
    if m >= 2:
        for w in schedules(m-2):
            yield "10" + w


def lucas(n):
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a+b
    return a


class TestOrbit(unittest.TestCase):
    def test_windows(self):
        for m in range(2, 22):
            orbit = ring(m)
            self.assertEqual(len(orbit), lucas(m+1))
            tape = orbit + orbit[:m]
            windows = {tape[i:i+m+1] for i in range(len(orbit))}
            self.assertEqual(len(windows), len(orbit))
            self.assertEqual(windows, {w for w in linear(m+1) if w[-1]+w[0] != "00"})
            self.assertTrue(set(schedules(m)) <= windows)

    def test_twenty_ticks(self):
        m, q, d = 20, 10, 5
        orbit = ring(m)
        tape = orbit + orbit[:m]
        self.assertLessEqual(len(tape), q**d)
        self.assertGreater(lucas(m), q**(d-1))
        self.assertEqual(len(set(schedules(m))), 10946)
        # Translation invariance reduces all pair separations to differences.
        for j in range(1, q**d):
            self.assertTrue(any(q*min(j % p, p - j % p) >= p
                                for p in (q**i for i in range(1, d+1))))
