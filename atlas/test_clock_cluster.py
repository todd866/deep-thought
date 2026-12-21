"""Exhaustive checks for cyclic tolerant-clock start clusters at N >= w."""
from itertools import combinations
import unittest


def allowed_patterns(w, n):
    length = n + w
    return [
        pat for pat in combinations(range(length), w)
        if not any(w <= b - a <= n for i, a in enumerate(pat) for b in pat[i + 1:])
    ]


def build_display(pat, e, n):
    length = n + 2 * e + 1
    disp = [0] * length
    for s in pat:
        for age in range(n + 1):
            pos = (s + age) % length
            disp[pos] = max(disp[pos], max(0, age - e))
    return disp


def good_starts(disp, e, n):
    length = len(disp)
    return tuple(
        s for s in range(length)
        if all(abs(disp[(s + age) % length] - age) <= e for age in range(n + 1))
    )


class ClockClusterTest(unittest.TestCase):
    def test_allowed_patterns_and_displays(self):
        for w in (1, 3, 5, 7):
            e = (w - 1) // 2
            for n in range(w, w + 5):
                length = n + w
                pats = allowed_patterns(w, n)
                if n > w:
                    expected = {
                        tuple(sorted((t + i) % length for i in range(w)))
                        for t in range(length)
                    }
                    self.assertEqual(len(pats), length)
                    self.assertEqual(set(pats), expected)
                else:
                    self.assertEqual(len(pats), 2 ** w)
                    for pat in pats:
                        self.assertEqual(len({x % w for x in pat}), w)
                        binary = [e + (i not in pat) for i in range(length)]
                        self.assertEqual(good_starts(binary, e, n), pat)
                for pat in pats:
                    disp = build_display(pat, e, n)
                    self.assertEqual(good_starts(disp, e, n), pat)

    def test_alternating_boundary_at_n_eq_w(self):
        for w in (1, 3, 5, 7):
            e, length = (w - 1) // 2, 2 * w
            for phase in (0, 1):
                alt = [e + ((i + phase) % 2) for i in range(length)]
                pat = tuple(range(phase, length, 2))
                self.assertEqual(build_display(pat, e, w), alt)
                self.assertEqual(good_starts(alt, e, w), pat)
                self.assertEqual(good_starts(alt, e, w + 1), ())


if __name__ == "__main__":
    unittest.main()
