"""Tests of the distinction between one observation fibre and its connected component."""
from unittest import TestCase

if __package__:
    from .reader_components import compare, _groups
else:
    from reader_components import compare, _groups


class ComponentTests(TestCase):
    def test_chain_is_connected_without_shared_record(self):
        logs = {"x": {0, 1}, "y": {1, 2}, "z": {3}}
        self.assertEqual(_groups(logs, 4), {frozenset((0, 1, 2)), frozenset((3,))})

    def test_global_decisions_after_one_error(self):
        for n in (1, 2, 4):
            scores = compare(n)
            self.assertEqual([s["components"] for s in scores.values()],
                             [1, 2, 2**n, 4**n])
            self.assertEqual(scores["survey"]["max_starts_per_record"], 3)
            self.assertEqual(scores["aimed"]["max_starts_per_record"], 2)
            self.assertEqual(scores["pair"]["max_starts_per_record"], 1)
            self.assertEqual(scores["aimed"]["size_histogram"], {2**n: 2**n})

    def test_reject_unsupported_ring(self):
        for n in (True, 3, 8):
            with self.assertRaises(ValueError):
                compare(n)
