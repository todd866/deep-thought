"""Exact search of touching half-turn balls, with no winding cutoff."""
import unittest


def drag36(z, a, b):
    # z contains twice each winding, including odd values at ties.
    t = [2-3*k for k in z]
    return sum(a*x*x+b*(x+2*y)**2 for x, y in zip(t, t[1:]+t[:1]))


def explore(n, a, b):
    assert a > 0 and b > 0
    start = (2, 0)*n
    cap = drag36(start, a, b)
    seen = {start}
    pending = [start]
    while pending:
        x = pending.pop()
        for i in range(len(x)):
            for d in (-1, 1):
                tie = x[:i]+(x[i]+d,)+x[i+1:]
                if drag36(tie, a, b) > cap:
                    continue
                y = x[:i]+(x[i]+2*d,)+x[i+1:]
                if y not in seen:
                    seen.add(y)
                    pending.append(y)
    return seen


class Gate(unittest.TestCase):
    def test_ties(self):
        for n in (2, 3, 4, 6):
            for a, b in ((1, 3), (101, 300), (1, 1), (299, 100)):
                self.assertIn((0, 2)*n, explore(n, a, b))

    def test_below(self):
        for n in (2, 3, 4, 6, 16):
            for a, b in ((1, 4), (99, 300), (1, 100)):
                start = (2, 0)*n
                expected = {start} | {start[:i]+(0,)+start[i+1:] for i in range(0, 2*n, 2)}
                self.assertEqual(explore(n, a, b), expected)
