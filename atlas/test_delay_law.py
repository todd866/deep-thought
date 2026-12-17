# atlas/test_delay_law.py
from itertools import product
import unittest
try:
    import atlas.delay_law as dl
except ImportError:
    import delay_law as dl

class DelayLawTest(unittest.TestCase):
    def test_validation(self):
        for bad in ((), (0,), (1, 1), (1, 2, 3), (1, 2, 8), (True,), [1]):
            self.assertFalse(dl.is_invertible(bad))
            self.assertRaises(ValueError, dl.first_prediction_time, bad, 0)
        for bad_m in (-1, 8, True):
            self.assertRaises(ValueError, dl.pullback, (2, 4, 1), bad_m)

    def test_all_168_3bit_maps_vs_bruteforce(self):
        maps = [u for u in product(range(8), repeat=3) if dl.is_invertible(u)]
        self.assertEqual(len(maps), 168)
        for u in maps:
            orbits = [[x] for x in range(8)]
            for _ in range(9):
                for seq in orbits:
                    seq.append(dl.step_state(u, seq[-1]))
            for s in range(1, 8):
                t0 = dl.first_prediction_time(u, s)
                self.assertTrue(1 <= t0 <= 3)
                obs = [tuple((st & s).bit_count() & 1 for st in seq) for seq in orbits]
                for t in range(t0 + 2):
                    groups = {}
                    for o in obs:
                        groups.setdefault(o[:t], []).append(o)
                    for h, g in groups.items():
                        res, nxt = dl.classify_history(u, s, h), {o[t] for o in g}
                        exp = ("open", None, 2) if t < t0 else ("forced", next(iter(nxt)), 1)
                        self.assertEqual((res.status, res.value, len(nxt)), exp)
                        if t == t0:
                            for m in range(t0, t0 + 7):
                                later, r = {o[m] for o in g}, dl.classify_history(u, s, h, m)
                                self.assertEqual((r.status, r.value, len(later)), ("forced", next(iter(later)), 1))
                    if t == t0 + 1:
                        self.assertEqual(dl.classify_history(u, s, (0,) * t0 + (1,)).status, "inconsistent")

    def test_cyclic_shift_ring(self):
        for n in (1, 2, 3, 4, 5, 8, 12):
            ring = dl.cyclic_shift(n)
            self.assertEqual([dl.first_prediction_time(ring, 1 << i) for i in range(n)], [n] * n)
            self.assertEqual(dl.classify_history(ring, 1, (0,) * (n - 1)).status, "open")
            h = tuple(i & 1 for i in range(n))
            for m in range(n, 2 * n + 1):
                r = dl.classify_history(ring, 1, h, m)
                self.assertEqual((r.status, r.value), ("forced", h[m % n]))

    def test_nonlinear_rotation_contrast(self):
        for k in (0, 1, 2, 3, 5, 11, 25):
            w = dl.rotation_word(k)
            self.assertEqual(len(w), 2 * k + 3)
            self.assertEqual([dl.classify_rotation(w, (1,), t) for t in range(1, k + 2)], [("forced", 0)] * k + [("open", None)])
            if k:
                self.assertEqual(dl.classify_rotation(w, (0,), 1), ("open", None))
                self.assertEqual(dl.classify_rotation(w, (1, 1), 2), ("inconsistent", None))

if __name__ == "__main__":
    unittest.main()
