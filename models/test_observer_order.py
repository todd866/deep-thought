from fractions import Fraction as F
import unittest
from models.observer_order import N, M, ranks, observe, decode


class OrderedGrid(unittest.TestCase):
    def test_all_orders_and_interior_counts(self):
        for d in range(1, M+1):
            orders = [ranks(r, d) for r in range(N)]
            for slot in zip(*orders):
                self.assertEqual(sorted(slot), list(range(N)))
            for r, order in enumerate(orders):
                for k in range(2, N-1):
                    mask = sum(1 << i for i, j in enumerate(order) if j < k)
                    self.assertEqual(decode(mask), (k, d-1, (k+F(2*d-1, 2*M)-F(1, 2))/N))

    def test_edges(self):
        for mask in (0, 1, (1 << N)-2, (1 << N)-1):
            with self.assertRaises(ValueError):
                decode(mask)
        for p in (F(1, 12), F(1, 2), F(11, 12)):
            for j in range(2*M):
                u = F(j, 2*M)
                k, tag, _ = decode(observe(p, u, 17))
                self.assertEqual(tag, j//2)
                self.assertEqual(k, sum(i+u < N*p for i in range(N)))


class DamagedGrid(unittest.TestCase):
    def test_distances(self):
        from models.observer_order import separation
        for m, expected in enumerate([1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 9, 9], 2):
            dist, x, y = separation(m)
            self.assertEqual(dist, expected)
            self.assertNotEqual(decode(x)[1], decode(y)[1])

    def test_sharp_tag_boundary(self):
        from models.observer_order import candidates, protected_tag, separation
        dist, x, y = separation(9)
        bits = [1 << i for i in range(N) if (x ^ y) >> i & 1]
        self.assertEqual(dist, 8)
        for e in range(5):
            erased = sum(bits[2*e:])
            obs = x ^ sum(bits[:e])
            with self.assertRaisesRegex(ValueError, "ambiguous"):
                protected_tag(obs, erased=erased, flips=e)
            if e < 4:
                self.assertEqual(protected_tag(obs, erased=erased ^ bits[-1], flips=e),
                                 decode(x)[1])
        with self.assertRaisesRegex(ValueError, "no compatible"):
            protected_tag(0)
        options = candidates((1 << 12)-1, flips=1)
        self.assertEqual(options, {(11, 0), (12, 0), (13, 0)})


class WaveformRadius(unittest.TestCase):
    def test_boundary(self):
        from models.observer_order import waveform_batch, protected_tag, THREE_FLIP_RADIUS
        for d in range(M):
            x = waveform_batch(3, F(d, M), 0)
            self.assertEqual(x.bit_count(), 21)
            self.assertEqual(protected_tag(x ^ 7, flips=3, margin=8), d)
        with self.assertRaises(ValueError):
            waveform_batch(3, 0, 0, THREE_FLIP_RADIUS-F(1, 10000))

    def test_peak_confusion_below_threshold(self):
        from models.observer_order import THREE_FLIP_RADIUS, candidates
        for r in (F(3), F(6), THREE_FLIP_RADIUS-F(1, 1000000)):
            excess = 29*(r+3)/(2*r) - 21
            u = min(excess/3, F(1, 56))
            p, q = (21+2*u)/29, F(20, 29)
            for level in (p, q):
                self.assertTrue(1 < r*(2*level-1) < 3)
            a, b = observe(p, u, 0), observe(q, F(27, 28), 7)
            self.assertEqual((decode(a)[:2], decode(b)[:2]), ((22, 0), (20, 13)))
            bits = [1 << j for j in range(N) if (a ^ b) >> j & 1]
            self.assertEqual(len(bits), 6)
            received = a ^ sum(bits[:3])
            self.assertEqual((received ^ b).bit_count(), 3)
            self.assertTrue({(22, 0), (20, 13)} <= candidates(received, flips=3, margin=7))


class TargetSelection(unittest.TestCase):
    def test_tag_survives_but_peak_erased(self):
        from models.observer_order import waveform_batch
        for d in range(1, M+1):
            for start in range(N):
                order = ranks(start, d)
                target = sum(1 << i for i, j in enumerate(order) if j < 18)
                self.assertEqual(decode(target)[:2], (18, d-1))
                for k in range(16, 22):
                    clean = sum(1 << i for i, j in enumerate(order) if j < k)
                    self.assertLessEqual((target ^ clean).bit_count(), 3)
                for peak in (1, 3):
                    clean = waveform_batch(peak, F(d-1, M), start)
                    self.assertLessEqual((target ^ clean).bit_count(), 3)

    def test_peak_survives(self):
        from models.observer_order import peak_batch, peak_decode
        for d in range(M):
            for start in range(N):
                for x, k in ((1, 18), (3, 25)):
                    self.assertEqual(peak_batch(x, F(d, M), start).bit_count(), k)
                    for damaged in range(k-3, k+4):
                        self.assertEqual(peak_decode((1 << damaged)-1), x)
        with self.assertRaises(ValueError):
            peak_decode(0)


class JointProtection(unittest.TestCase):
    def test_cross_tag_certificate(self):
        from models.observer_order import _runs
        distance = min((x ^ y).bit_count()
                       for k in range(18, 30) for x in [(1 << k)-1]
                       for d in range(2, 19) for r in range(37)
                       for h, y in _runs(r, d, 8, 37) if h >= 18)
        self.assertEqual(distance, 7)

    def test_joint_decode(self):
        from models.observer_order import joint_batch, joint_decode
        for d in range(18):
            for x in (1, 3):
                word = joint_batch(x, F(d, 18), (d*7) % 37)
                self.assertEqual(word.bit_count(), 22 if x == 1 else 29)
                for bad in (7, (1 << 36) | (1 << 14) | 2):
                    self.assertEqual(joint_decode(word ^ bad, binary_peak=True), (d, x))
        self.assertEqual(joint_decode(joint_batch(0, F(3, 4), 7)), (13, None))
        with self.assertRaises(ValueError):
            joint_decode(0)

    def test_short_prime_obstruction(self):
        for n in (29, 31):
            length = (n-21)//2
            for omitted in range(1, n//2+1):
                strides = set(range(1, n//2+1))
                if n == 31:
                    strides.remove(omitted)
                d = next(s for s in (1, 3) if {s, 2*s} <= strides)
                masks = [sum(1 << (j*s % n) for j in range(length))
                         for s in (d, 2*d)]
                self.assertEqual((masks[0] ^ masks[1]).bit_count(), 4)


class SlotOrder(unittest.TestCase):
    def test_original_collision(self):
        from models.observer_order import _drop, joint_batch
        a = joint_batch(3, F(4, 18), 24)
        b = joint_batch(3, F(15, 18), 0)
        self.assertGreaterEqual((a ^ b).bit_count(), 7)
        self.assertEqual(_drop(a, 20), _drop(b, 0))

    def test_all_deletions(self):
        from models.observer_order import _deletion_records
        seen = {}
        cases = 0
        for word, tag, k in _deletion_records(7):
            cases += 1
            self.assertEqual(seen.setdefault(word, tag), tag)
            self.assertIn(word.bit_count(), (k, k-1))
        self.assertEqual((cases, len(seen)), (295704, 124947))

    def test_mixed_interface(self):
        from models.observer_order import _drop, timed_batch, timed_decode
        for x in (1, 3):
            w = timed_batch(x, F(5, 6), 0)
            self.assertEqual(timed_decode(w ^ 7, 37, binary_peak=True), (15, x))
            self.assertEqual(timed_decode(_drop(w, 0), 36, binary_peak=True), (15, x))
        with self.assertRaises(ValueError):
            timed_decode(0, 35)
