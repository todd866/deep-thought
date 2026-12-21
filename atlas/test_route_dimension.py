"""Independent finite checks for reversible crossings and restricted probes."""
import unittest


def cross(x, mask):
    visible, hidden = x
    return 1-visible, hidden ^ mask


def probe(x, index):
    visible, hidden = x
    return visible ^ ((hidden >> index) & 1), hidden


class Routes(unittest.TestCase):
    def test_identical_displays(self):
        for n in range(10):
            answers = set()
            displays = set()
            for mask in range(1 << n):
                x = (0, 0)
                trace = []
                for i in range(n):
                    for command in (mask & (1 << i), 0):
                        y = cross(x, command)
                        self.assertEqual(cross(y, command), x)
                        trace.append(y[0])
                        x = y
                self.assertEqual(x, (0, mask))
                for i in range(n):
                    self.assertEqual(probe(probe(x, i), i), x)
                displays.add(tuple(trace))
                answers.add(tuple(probe(x, i)[0] for i in range(n)))
            self.assertEqual(displays, {(1, 0)*n})
            self.assertEqual(len(answers), 1 << n)
            if n:
                self.assertEqual(len({a[:-1] for a in answers}), 1 << (n-1))

    def test_plain_round_trip_keeps_no_memory(self):
        for mask in range(256):
            self.assertEqual(cross(cross((0, 0), mask), mask), (0, 0))
