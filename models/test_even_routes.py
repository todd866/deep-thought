"""Recheck accepted routes without using sector masks or the GF(2) row code."""
from itertools import product
from unittest import TestCase

if __package__:
    from . import even_routes as routes
else:
    import even_routes as routes


def replay(bits, route):
    cells = list(zip(bits[:4], bits[4:]))
    sites = dict(route)
    word = 0
    for k in range(1, route[-1][0] + 1):
        cells = [(v, cells[j-1][0] ^ cells[j-1][1])
                 for j, (_, v) in enumerate(cells)]
        if k in sites:
            word = (word << 1) | cells[sites[k]][1]
    return word


class EvenRoutesTests(TestCase):
    def test_one_flip_balls_are_disjoint(self):
        report = routes.audit()
        for name, length, finish in (("sparse", 14, 32), ("dense", 15, 30)):
            route = report[name]["route"]
            self.assertEqual((len(route), route[-1][0]), (length, finish))
            self.assertEqual(report[name]["distance"], 3)
            seen = set()
            for bits in product((0, 1), repeat=8):
                word = replay(bits, route)
                ball = {word} | {word ^ (1 << i) for i in range(length)}
                self.assertTrue(seen.isdisjoint(ball))
                seen.update(ball)
            self.assertEqual(len(seen), 256 * (length + 1))

    def test_all_local_designs_and_windows(self):
        report = routes.audit()
        self.assertEqual((report["local_multisets"], report["valid_multisets"]), (31824, 24))
        self.assertEqual(report["phase_loads"], [{"counts": (0, 3, 4), "designs": 24}])
        self.assertEqual(report["ordered_design_pairs_that_fit"], {"14": 0, "15": 0, "16": 16})
        for route in routes.fit(16):
            self.assertEqual(routes.distance(route), 3)

    def test_one_sensor_one_tick(self):
        for route in ((), ((1, 0),), ((0, 0),), ((2, 4),), ((4, 0), (4, 1))):
            with self.assertRaises(ValueError):
                routes.distance(route)
