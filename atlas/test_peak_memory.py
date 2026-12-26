"""Optimal finite-horizon permutations. '+' denotes forward, '-' a dip."""
from itertools import permutations, product
import unittest


def words(n):
    rows = ['']
    for _ in range(n):
        rows = [w+c for w in rows for c in '+-' if not (c == '-' and w.endswith('-'))]
    return rows


def update(w, c):
    if not w:
        return w
    v = w[1:]+'+' if w[0] == '+' else w[::-1]
    if c == '-' and not v.endswith('-+'):
        # Toggle iff the penultimate slot is absent or positive.
        return v[:-1] + ('-' if v[-1] == '+' else '+')
    return v


def pulse(w):
    return not w.endswith('-')


class PeakMemory(unittest.TestCase):
    def test_smaller_machines(self):
        # By relabelling, start at 0. Try every pair of permutations.
        # A common reachable state across the two roles rules out every flag.
        for n, minimum in [(1, 2), (2, 3), (3, 5)]:
            for size in range(1, minimum):
                for up, down in product(permutations(range(size)), repeat=2):
                    peak, dip = {0}, set()
                    all_peaks, all_dips = {0}, set()
                    for _ in range(n):
                        peak, dip = ({up[i] for i in peak | dip},
                                     {down[i] for i in peak})
                        all_peaks.update(peak)
                        all_dips.update(dip)
                    self.assertTrue(all_peaks & all_dips)

    def test_permutations(self):
        for n in range(17):
            states = words(n)
            for c in '+-':
                self.assertEqual(sorted(update(w, c) for w in states), sorted(states))

    def test_exact_capacity(self):
        a, b = 1, 2
        for n in range(17):
            states = words(n)
            self.assertEqual(len(states), a)
            a, b = b, a+b
            for path in states:
                w = '+'*n
                position = high = pulses = 0
                for c in path:
                    pulses += c == '+' and pulse(w)
                    position += 1 if c == '+' else -1
                    high = max(high, position)
                    self.assertEqual(pulses, high)
                    w = update(w, c)
                    self.assertEqual(pulse(w), position == high)
                self.assertEqual(w, path)

    def test_export(self):
        for c in '+-':
            def exchange(peak, blank):
                return (not blank, peak) if c == '+' else (not peak, blank)
            self.assertEqual(len({exchange(*p) for p in product([False, True], repeat=2)}), 4)
            for peak in (False, True):
                if peak or c == '+':
                    self.assertEqual(exchange(peak, False), (c == '+', peak and c == '+'))


if __name__ == '__main__':
    unittest.main()
