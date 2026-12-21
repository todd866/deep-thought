"""Exhaustive checks for tolerant-clock readout windows at N > w."""
import unittest


def display_intervals(e, n):
    w = 2 * e + 1
    intervals = []
    for j in range(n + w):
        ages = [j - s for s in range(w) if 0 <= j - s <= n]
        intervals.append((
            max(max(0, age - e) for age in ages),
            min(age + e for age in ages),
        ))
    return intervals


def separates_end_phases(intervals, k):
    length = len(intervals)
    for p in range(length):
        for q in range(p + 1, length):
            if not any(
                intervals[(p - t) % length][1] < intervals[(q - t) % length][0]
                or intervals[(q - t) % length][1] < intervals[(p - t) % length][0]
                for t in range(k)
            ):
                return False
    return True


def good_starts(disp, e, n):
    length = len(disp)
    return tuple(
        s for s in range(length)
        if all(
            max(0, age - e) <= disp[(s + age) % length] <= age + e
            for age in range(n + 1)
        )
    )


def end_windows(disp, k):
    length = len(disp)
    return {tuple(disp[(p - t) % length] for t in range(k)) for p in range(length)}


class ClockReadoutTest(unittest.TestCase):
    def test_disjoint_interval_window_and_clamped_ramp(self):
        for e in range(6):
            w = 2 * e + 1
            for n in range(2 * e + 2, 2 * e + 13):
                length = n + w
                intervals = display_intervals(e, n)
                self.assertTrue(all(lo <= hi for lo, hi in intervals))
                self.assertTrue(separates_end_phases(intervals, w))
                self.assertFalse(separates_end_phases(intervals, w - 1))

                ramp = [max(e, min(j - e, n - e)) for j in range(length)]
                self.assertTrue(all(lo <= v <= hi for v, (lo, hi) in zip(ramp, intervals)))
                self.assertEqual(good_starts(ramp, e, n), tuple(range(w)))
                self.assertEqual(len(end_windows(ramp, w)), length)
                self.assertLess(len(end_windows(ramp, w - 1)), length)


if __name__ == "__main__":
    unittest.main()
