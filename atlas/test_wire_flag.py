"""Compare the one-bit reader against actual update gaps withheld from it."""
from itertools import cycle, islice, product
import unittest

from atlas.wire_events import arrivals, flag_step, wait_reports


def raw_events(w, k):
    windows = [(w+w)[i:i+k] for i in range(len(w))]
    return [(i, v) for i, v in enumerate(windows) if windows[i-1] != v]


def check(test, w, k):
    raw = raw_events(w, k)
    if not raw:
        return
    n = len(w)//2
    delay = 2*n-k
    times, views = zip(*raw)
    length = len(raw)
    start = (None,)*delay
    expected = tuple((times[(m+1) % length]-t-1) % (2*n) if all(v) else None
                     for m, (t, v) in enumerate(raw))
    # A fresh reader has no obligation for a marker before its first read.
    forecast = start+expected+expected
    values = tuple(islice(wait_reports(n, k, cycle(views)), len(forecast)))
    test.assertEqual(values, forecast)


class WireFlagTests(unittest.TestCase):
    def test_all_words_all_widths_and_origins(self):
        # All rotations are included in the enumeration.
        for n in range(2, 7):
            for pairs in product(((0, 1), (1, 0), (1, 1)), repeat=n):
                first, second = zip(*pairs)
                for k in range(n, 2*n-1):
                    check(self, first+second, k)

    def test_same_row_same_index_opposite_reporting_decisions(self):
        for n in (2, 3, 4, 12, 20, 28, 44):
            for k in range(n, 2*n-1):
                delay = 2*n-k
                a = (1,)*(2*n-1)+(0,)
                c = 1 if k == n else 0
                b = tuple(int(t not in (c, k)) for t in range(2*n))
                u, v = arrivals(a, k), arrivals(b, k)
                self.assertEqual(u[delay], v[delay])
                self.assertEqual(list(wait_reports(n, k, u))[delay], delay-1)
                self.assertIsNone(list(wait_reports(n, k, v))[delay])

    def test_even_parity_needs_the_last_read(self):
        for n in (2, 4, 12, 28):
            for k in range(n, 2*n-1):
                delay = 2*n-k
                x = (0,)*(delay-1)+(1,)*k
                u, v = (arrivals(x+(b,), k) for b in (0, 1))
                self.assertEqual(u[:2*delay-1], v[:2*delay-1])
                for stream, result in ((u, 0), (v, 1)):
                    rows = islice(cycle(stream), 2*delay)
                    values = list(wait_reports(n, k, rows))
                    self.assertEqual(values, [None]*(2*delay-1)+[result])

    def test_four_slot_example(self):
        for raw, report in (("11111110", 3), ("10110111", None)):
            rows = arrivals(tuple(map(int, raw)), 4)
            self.assertEqual(rows[4], (0, 1, 1, 1))
            self.assertEqual(list(wait_reports(4, 4, rows[:5])), [None]*4+[report])

    def test_no_full_row_no_report(self):
        # Some number of vacancies exists, but no run reaches the width.
        w = (0, 1, 1, 0, 1, 0, 1, 1)
        events = arrivals(w, 4)
        self.assertTrue(events)
        self.assertEqual(list(wait_reports(4, 4, events)), [None]*len(events))

    def test_one_shot_iterable_and_incomplete_wait(self):
        w = (1,)*7+(0,)
        count = []
        def source():
            for row in arrivals(w, 4):
                count.append(1)
                yield row
        output = wait_reports(4, 4, source())
        self.assertEqual(list(islice(output, 4)), [None]*4)
        self.assertEqual(len(count), 4)
        self.assertEqual(next(output), 3)
        self.assertEqual(len(count), 5)
        self.assertEqual(list(wait_reports(4, 4, [(1,)*4])), [None])

    def test_bad_geometry_or_input(self):
        for n, k in ((1, 1), (4, 3), (4, 7), (4, 8), (2, 2.5)):
            with self.assertRaises(ValueError):
                flag_step(n, k, False, (1,)*4)
        for flag, row in ((1, (1,)*4), (True, (1,)*3), (False, (1, 0, 1, -1))):
            with self.assertRaises(ValueError):
                flag_step(4, 4, flag, row)
