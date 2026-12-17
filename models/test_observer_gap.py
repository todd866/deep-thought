from fractions import Fraction as F
import unittest

from models.observer_gap import schedule, first_ambiguity


class ObservationGaps(unittest.TestCase):
    def test_minimal(self):
        for k in range(6):
            e = F(k, 24)
            for j in range(1, 49):
                length = F(j, 24)
                gaps = schedule(length, e)
                self.assertEqual(sum(gaps), length)
                self.assertIsNone(first_ambiguity(gaps, e))
                if len(gaps) > 1:
                    self.assertGreaterEqual(length, e+(len(gaps)-1)*(F(1, 2)-2*e))

    def test_anchor_and_equality(self):
        e = F(1, 8)
        self.assertIsNone(first_ambiguity([F(1, 4)], e))
        self.assertEqual(first_ambiguity([e, F(1, 4)], e), (1, e, F(3, 8)))
        self.assertEqual(first_ambiguity([F(3, 8)], e), (0, 0, F(3, 8)))

    def test_independent_grid_reachability(self):
        # Two symmetric paths, positive magnitude measured in sixteenths.
        for e in range(4):
            for p in range(10):
                for d in range(10):
                    possible = any(a <= e and abs(8-b) <= e and abs(b-a) <= d
                                   for a in range(p+1) for b in range(9))
                    gaps = [F(1, 16)]*p + [F(d, 16)]
                    self.assertEqual(first_ambiguity(gaps, F(e, 16)) is not None,
                                     possible)


class ConstantVelocity(unittest.TestCase):
    def test_minimum_and_lifts(self):
        from itertools import product
        from models.observer_gap import velocity_lift, velocity_times
        for e in (F(1, 8), F(1, 16), F(1, 5)):
            c = F(1, 2)-e
            for n in range(1, 6):
                horizon = c*(c/e)**(n-1)
                times = velocity_times(horizon, e)
                self.assertEqual(len(times), n+1)
                self.assertEqual(times[-1], horizon)
                for v in [-1, F(-1, 3), 0, F(2, 3), 1]:
                    for errors in product([-e, e], repeat=n+1):
                        raw = tuple(v*t+a for t, a in zip(times, errors))
                        wrapped = [(t, x % 1) for t, x in zip(times, raw)]
                        self.assertEqual(velocity_lift(wrapped, e), raw)

    def test_tie(self):
        from models.observer_gap import velocity_lift
        # v = ±1/2, errors cancel the first sample and enlarge the second.
        e = F(1, 8)
        samples = [(F(1, 4), 0), (F(3, 4), F(1, 2))]
        for v in (F(-1, 2), F(1, 2)):
            self.assertEqual([((v*t + a) % 1) for (t,_),a in
                              zip(samples, (-v/4, v/4))], [0, F(1, 2)])
        with self.assertRaises(ValueError):
            velocity_lift(samples, e)


class VelocitySpan(unittest.TestCase):
    def test_matching_bounds(self):
        from models.observer_gap import drift_lift, drift_schedule
        e = F(1, 8)
        for d, n in [('0', 7), ('.001', 7), ('.01', 10), ('.05', 25),
                     ('.1', 45), ('.5', 204), ('1', 400), ('2', 400)]:
            times, lower = drift_schedule(100, e, d)
            self.assertEqual((times[-1], len(times), lower), (100, n, n))
            for sign in (-1, 1):
                s = x = F(0)
                raw = []
                for i, t in enumerate(times):
                    speed = sign*(1-F(d)*(i % 2))
                    x += speed*(t-s)
                    raw.append(x+(-1)**i*sign*e)
                    s = t
                data = [(t, z % 1) for t, z in zip(times, raw)]
                self.assertEqual(drift_lift(data, e, d), tuple(raw))

    def test_clock_and_tie(self):
        from models.observer_gap import drift_cap, drift_lift, drift_schedule
        e, d = F(1, 8), F(1, 4)
        with self.assertRaises(ValueError):
            drift_schedule(1, e, d, F(1, 2))
        s = F(1, 4)
        t = drift_cap(s, e, d)
        for sign in (-1, 1):
            a = sign*F(1, 2)
            b = sign*F(3, 4)
            self.assertEqual((a*s-sign*e) % 1, 0)
            self.assertEqual((a*s+b*(t-s)+sign*e) % 1, F(1, 2))
        with self.assertRaises(ValueError):
            drift_lift([(s, 0), (t, F(1, 2))], e, d)

    def test_nonzero_prediction(self):
        from models.observer_gap import drift_lift
        # At s=1 the lifted reading .4 follows two earlier safe reads.
        # At t=3.9 the scaled prediction is 1.56. Both extremes are .49 away.
        e = F(1, 10)
        for v, sign in [(F(3, 10), -1), (F(1, 2), 1)]:
            times = [F(1, 4), F(1, 2), F(1), F(39, 10)]
            raw = [v/4, v/2, F(2, 5), v*times[-1]+sign*e]
            self.assertEqual(abs(raw[-1]-raw[2]*times[-1]), F(49, 100))
            data = [(t, z % 1) for t, z in zip(times, raw)]
            self.assertEqual(drift_lift(data, e, 0), tuple(raw))


class PhaseEnvelope(unittest.TestCase):
    def test_balanced_witness(self):
        from models.observer_gap import envelope_cap, envelope_witness
        e = F(1, 8)
        for a in (0, F(1, 16), e, F(1, 2)):
            for s in (0, F(1, 16), e, 1, 50):
                cap = envelope_cap(s, e, a)
                for t in (cap, cap+1, cap*100):
                    y, c, v = envelope_witness(s, t, e, a)
                    self.assertTrue(0 <= y <= min(s, e))
                    self.assertTrue(0 <= c-y <= t-s)
                    self.assertTrue(0 <= v <= 1)
                    self.assertTrue(0 <= v*s-y == c-v*t <= a)
                    self.assertEqual((c+e) % 1, (-c-e) % 1)

    def test_envelope_caps(self):
        from models.observer_gap import envelope_schedule
        for a, expected in [(0, 7), (F(1, 32), 9), (F(1, 16), 12),
                            (F(3, 32), 22), (F(1, 8), 400), (1, 400)]:
            times, lower = envelope_schedule(100, F(1, 8), a)
            self.assertEqual((len(times), lower), (expected, expected))
