"""Exhaustive report mutations for the single-reader policies."""
from itertools import product
import unittest

if __package__:
    from .read_error import audit, decode
else:
    from read_error import audit, decode


def case(n, strategy, state, errors):
    # Inputs deliberately use a different key order from the documentation.
    return audit(dict(errors=errors, strategy=strategy, n=n, state=list(state)))


class ReadErrorTests(unittest.TestCase):
    def test_all_starts_and_all_permitted_errors(self):
        for n in (1, 2, 4):
            for state in product((0, 1), repeat=2*n):
                self.assertTrue(case(n, "two", state, [])["exact"])
                for policy, size in (("five", 5*n), ("three_plus_two", 3*n+2),
                                     ("forward", 3*n+2)):
                    for index in range(-1, size):
                        out = case(n, policy, state, [] if index < 0 else [index])
                        self.assertEqual(out["estimate"], list(state), (policy, index))
                        self.assertEqual(out["last_tick"], n*size)
                        self.assertTrue(out["within_guarantee"])
                        if policy == "forward":
                            sites = out["sites"]
                            self.assertEqual(sorted(sites), sites)
                            self.assertEqual(set(sites), set(range(n)))

    def test_actual_times_and_replay(self):
        start = [1, 0, 0, 1, 1, 1, 0, 0]
        for strategy in ("two", "five", "three_plus_two", "forward"):
            out = case(4, strategy, start, [4])
            physical = list(zip(start[:4], start[4:]))
            record = []
            for k, site in enumerate(out["sites"]):
                for _ in range(4):
                    physical = [(p[1], q[0] ^ q[1]) for p, q in
                                zip(physical, physical[-1:] + physical[:-1])]
                record.append(physical[site][1] ^ int(k == 4))
            self.assertEqual(record, out["reports"])
            # No corruption index, route or true state is available to the decoder.
            replies = iter(record)
            route = []

            def replay(j):
                route.append(j)
                return next(replies)

            self.assertEqual(decode(4, strategy, replay), out["estimate"])
            self.assertEqual(route, out["sites"])
            self.assertEqual(out["exact"], strategy != "two")

    def test_retry_site_and_tail(self):
        state = [0] * 8
        early = case(4, "forward", state, [3])
        self.assertEqual(early["sites"], [0]*3 + [1]*5 + [2]*3 + [3]*3)
        late = case(4, "three_plus_two", state, [3])
        self.assertEqual(late["sites"], [0]*3 + [1]*3 + [2]*3 + [3]*3 + [1]*2)
        self.assertTrue(case(4, "forward", state, [13])["exact"])

    def test_two_errors_can_hide_in_valid_triple(self):
        for name in ("three_plus_two", "forward"):
            out = case(4, name, [0]*8, [0, 1])
            self.assertFalse(out["within_guarantee"])
            self.assertFalse(out["exact"])
            self.assertIsNotNone(out["estimate"])

    def test_large_clock(self):
        for n in (8, 16, 32):
            for name in ("five", "three_plus_two", "forward"):
                state = [int((j*j + 3*j) % 7 < 3) for j in range(2*n)]
                self.assertTrue(case(n, name, state, [3*n-1])["exact"])

    def test_invalid(self):
        sample = dict(n=2, state=[1, 0, 1, 1], strategy="forward", errors=[])
        for bad in (dict(n=True), dict(n=3), dict(errors=[1,1]), dict(errors=[8]),
                    dict(errors=[False]), dict(strategy=[]), dict(state=[1,0,2,1])):
            with self.assertRaises(ValueError):
                audit({**sample, **bad})
