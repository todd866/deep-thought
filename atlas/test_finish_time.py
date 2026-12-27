from itertools import permutations, product
import unittest

from atlas.finish_time import build, observe
from atlas.record_fit import Machine


def enumerate_devices(n, maximum):
    """Fix only the preparation names, then enumerate ticks and displays."""
    seeds = tuple(range(n))
    for size in range(n, maximum+1):
        for tick in permutations(range(size)):
            for labels in product(seeds, repeat=size-n):
                machine = Machine(seeds, tick, seeds+labels, (), ())
                try:
                    answer, times, clock = observe(machine)
                except ValueError:
                    continue
                yield size, answer, times, clock, tick


class FirstAnswerTests(unittest.TestCase):
    def test_all_small_optima(self):
        # Search every device up through the largest needed unclocked
        # minimum. The input rule, waiting time and shortcut are not fixed.
        for n, earliest, maximum in ((2, 3, 5), (3, 2, 7), (4, 1, 6)):
            minima = {}
            for size, answer, times, clock, tick in enumerate_devices(n, maximum):
                if min(times) < earliest:
                    continue
                shared = answer[0] in answer[1:]
                if not shared:
                    self.assertTrue(clock)
                if size > minima.setdefault(answer, size):
                    continue
                self.assertEqual(clock, not shared)
                if shared:
                    i = times.index(earliest+1)
                    self.assertNotEqual(i, 0)
                    self.assertEqual(answer[i], answer[0])
                    self.assertEqual(tick[i], 0)
                    self.assertEqual(sum(times), n*earliest+1)
                else:
                    self.assertEqual(times, (earliest,)*n)
            for b in product(range(1, n), repeat=n):
                self.assertEqual(minima[b], len(build(b, earliest).step))

    def test_all_blanks_and_both_costs(self):
        for n in range(2, 6):
            for z in range(n):
                for b in product([x for x in range(n) if x != z], repeat=n):
                    shared = b.count(b[z]) > 1
                    for require in (False, True):
                        m = build(b, 3, z, clock=require)
                        values, times, clock = observe(m, z)
                        self.assertEqual(values, b)
                        self.assertEqual(clock, require or not shared)
                        self.assertEqual(len(m.step), 3*n+n-len(set(b))-(0 if clock else 3))
                        self.assertEqual(sorted(times), [3]*(n-1)+[3 if clock else 4])

    def test_same_histogram(self):
        a = build((1, 1, 2, 3), 100)
        b = build((2, 1, 1, 3), 100)
        self.assertEqual((len(a.step), len(b.step)), (301, 401))
        self.assertEqual(observe(a)[1], (100, 101, 100, 100))
        self.assertEqual(observe(b)[1], (100,)*4)

    def test_invalid(self):
        for b, first in (((0, 1), 2), ((1, 1), 0), ((1, 2), 1), ((), 1)):
            with self.assertRaises(ValueError):
                build(b, first)
        with self.assertRaises(ValueError):
            observe(Machine((0,), (0,), (0,), (), ()))
