import unittest
from collections import Counter
from itertools import permutations

from atlas.orbit_click import OneClick, by_subsets, rot
from atlas.orbit_machine import counts


class OneClickTests(unittest.TestCase):
    def test_minima_against_explicit_constructions(self):
        for k in range(1, 8):
            replay, cheap, protected, reuse = by_subsets(k)
            self.assertEqual((replay, reuse), counts(k, 1))
            for reversible, size in ((False, cheap), (True, protected)):
                device = OneClick(k, reversible)
                self.assertEqual(len(device.ids), cheap)
                self.assertEqual(len(device.view), size)
                self.assertEqual(set(device.lap), set(range(size)))
                if reversible:
                    self.assertEqual(set(device.click), set(range(size)))
                # Every state has its advertised infinite passive stream.
                for s, after in enumerate(device.lap):
                    self.assertEqual(device.view[after], rot(device.view[s]))
                # Every possible pre-click state has its prescribed successor.
                for (a, probes), s in device.ids.items():
                    self.assertEqual(device.view[s], a)
                    self.assertEqual(device.lap[s], device.ids[rot(a), rot(probes)])
                    self.assertEqual(device.view[device.click[s]], probes[0])

    def test_only_scalar_output_for_every_program_through_five(self):
        for k in range(1, 6):
            for reversible in (False, True):
                device = OneClick(k, reversible)
                for p in permutations(range(k)):
                    for x in range(k):
                        s = device.load(p, x)
                        for _ in range(k+1):
                            self.assertEqual(device.read(s), x)
                            t, y = device.click[s], (x+1) % k
                            for _ in range(k+1):
                                self.assertEqual(device.read(t), y)
                                t, y = device.lap[t], p[y]
                            s, x = device.lap[s], p[x]

    def test_first_collision_and_rotating_overhead(self):
        for k, expected in ((5, (16, 18)), (6, (65, 87))):
            device = OneClick(k)
            rows = Counter(a for a, _ in device.ids)
            targets = Counter(b[0] for _, b in device.ids)
            self.assertEqual((rows[(0,)], targets[(0,)]), expected)
            self.assertEqual(Counter(device.view)[(0,)], expected[1])
        self.assertEqual((targets[(0, 1)], targets[(1, 0)]), (18, 16))
        self.assertEqual(Counter(device.view)[(1, 0)], 18)
        self.assertEqual(sum(max(rows[s], targets[s]) for s in rows), 3966)
        self.assertEqual(len(device.view), 3978)

    def test_unvisited_pair_requires_another_click(self):
        device = OneClick(4)
        a = (0, 1, 2, 3)
        b = (0, 1, 3, 2)
        self.assertEqual(device.load(a, 0), device.load(b, 0))
        self.assertNotEqual(a[2], b[2])
        self.assertNotEqual(device.load(a, 1), device.load(b, 1))

    def test_larger_counts(self):
        self.assertEqual(by_subsets(8), (109600, 272008, 289832, 322560))
        self.assertEqual(by_subsets(10), (9864100, 29693810, 32068580, 36288000))
