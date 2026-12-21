"""Integer arithmetic checks of the arbitrary-input witness on a common grid."""
import itertools
import math
import unittest


def above(q, a, b):
    return (b // math.gcd(a, b)) % q == 0


def realise(q, taps):
    if any(not (above(q, a, b) or above(q, b, a))
           for a, b in itertools.combinations(taps, 2)):
        return None
    period = q * math.lcm(*taps)
    phases = [0]
    for a in taps:
        m = math.prod(a // math.gcd(a, b) for b in taps if above(q, a, b))
        step = m * (period // (q * a))
        phases = [(x + i * step) % period for x in phases for i in range(q)]
    return period, phases


def verify(q, taps):
    period, phases = realise(q, taps)
    margin = period // q
    assert len(set(phases)) == q**len(taps)
    for x, y in itertools.combinations(phases, 2):
        assert any(margin <= (a * (x-y)) % period <= period-margin for a in taps)


class TestOrder(unittest.TestCase):
    def test_conflicts(self):
        for taps in [(2, 3), (8, 9)]:
            verify(2, taps)
            verify(3, taps)
            self.assertIsNone(realise(6, taps))
        verify(6, (5, 6, 36))

    def test_construction(self):
        for q in range(2, 8):
            for taps in itertools.combinations(range(1, 17), 3):
                if realise(q, taps):
                    verify(q, taps)
                    verify(q, tuple(reversed(taps)))
