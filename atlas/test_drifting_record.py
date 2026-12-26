import cmath
import math
import unittest


def reading(state, theta):
    x, y, z, w = state
    return (x, y, z * math.cos(theta) + w * math.sin(theta))


def proj_matrix(theta):
    return (
        (1.0, 0.0, 0.0, 0.0),
        (0.0, 1.0, 0.0, 0.0),
        (0.0, 0.0, math.cos(theta), math.sin(theta)),
    )


def gram_participation(thetas):
    n = len(thetas)
    g = [[0.0] * 4 for _ in range(4)]
    for t in thetas:
        p = proj_matrix(t)
        for i in range(4):
            for j in range(4):
                g[i][j] += sum(p[r][i] * p[r][j] for r in range(3)) / n
    tr_g = sum(g[i][i] for i in range(4))
    tr_g2 = sum(g[i][j] * g[j][i] for i in range(4) for j in range(4))
    return (tr_g * tr_g) / tr_g2


def closed_form_participation(thetas):
    m2 = sum(cmath.exp(2j * t) for t in thetas) / len(thetas)
    return 18.0 / (5.0 + abs(m2) ** 2)


def two_time_det(t1, t2):
    return math.cos(t1) * math.sin(t2) - math.sin(t1) * math.cos(t2)


def recover_state(r1, t1, r2, t2, tol=1e-12):
    det = two_time_det(t1, t2)
    if abs(det) <= tol:
        raise ValueError("singular two-time pair")
    z = (r1[2] * math.sin(t2) - r2[2] * math.sin(t1)) / det
    w = (-r1[2] * math.cos(t2) + r2[2] * math.cos(t1)) / det
    return (0.5 * (r1[0] + r2[0]), 0.5 * (r1[1] + r2[1]), z, w)


class TestToyProjectionModel(unittest.TestCase):
    def test_reading_matches_projection_matrix(self):
        state = (1.5, -2.0, 0.7, -3.4)
        for theta in (0.0, 0.4, math.pi / 2, 2.3):
            projected = tuple(
                sum(row[j] * state[j] for j in range(4))
                for row in proj_matrix(theta)
            )
            for a, b in zip(reading(state, theta), projected):
                self.assertAlmostEqual(a, b, places=12)

    def test_participation_closed_form_across_schedules(self):
        schedules = {
            "quarter_turns": [k * math.pi / 2 for k in range(4)],
            "half_turn_alias": [0.3 + k * math.pi for k in range(6)],
            "irregular": [0.0, 0.27, 1.13, 1.9, 2.41, 4.02, 5.18],
            "near_alias": [k * (math.pi + 0.02) for k in range(16)],
        }
        for name, thetas in schedules.items():
            with self.subTest(schedule=name):
                self.assertAlmostEqual(
                    gram_participation(thetas),
                    closed_form_participation(thetas),
                    places=12,
                )
        self.assertAlmostEqual(gram_participation(schedules["quarter_turns"]), 3.6, places=12)
        self.assertAlmostEqual(gram_participation(schedules["half_turn_alias"]), 3.0, places=12)
        d_near = gram_participation(schedules["near_alias"])
        self.assertGreater(d_near, 3.0)
        self.assertLess(d_near, 3.15)

    def test_two_time_determinant_quarter_recovery_and_half_blindness(self):
        state = (1.5, -2.0, 0.7, -3.4)
        t1 = 0.4
        for t2 in (0.4, 1.1, t1 + math.pi / 2, t1 + math.pi, 4.7):
            self.assertAlmostEqual(two_time_det(t1, t2), math.sin(t2 - t1), places=12)

        # Quarter turn: |det| = 1, recovers full 4D state and exposes hidden component.
        t_q = t1 + math.pi / 2
        self.assertAlmostEqual(two_time_det(t1, t_q), 1.0, places=12)
        r1, rq = reading(state, t1), reading(state, t_q)
        hidden = -state[2] * math.sin(t1) + state[3] * math.cos(t1)
        self.assertAlmostEqual(rq[2], hidden, places=12)
        for a, b in zip(recover_state(r1, t1, rq, t_q), state):
            self.assertAlmostEqual(a, b, places=12)

        # Half turn: det = 0, blind to perturbations along (0, 0, -sin t1, cos t1).
        t_h = t1 + math.pi
        rh = reading(state, t_h)
        self.assertAlmostEqual(two_time_det(t1, t_h), 0.0, places=12)
        self.assertAlmostEqual(gram_participation([t1, t_h]), 3.0, places=12)
        with self.assertRaises(ValueError):
            recover_state(r1, t1, rh, t_h)

        alt = (state[0], state[1], state[2] - 5.0 * math.sin(t1), state[3] + 5.0 * math.cos(t1))
        for t in (t1, t_h):
            for a, b in zip(reading(state, t), reading(alt, t)):
                self.assertAlmostEqual(a, b, places=12)

    def test_matched_detuning_ln6_vs_ln14_relative_to_ln2_plus_ln3(self):
        ref = math.log(2) + math.log(3)
        b6, b14 = math.log(6), math.log(14)
        self.assertAlmostEqual(b6, ref, places=15)

        n, eps = 16, 0.01
        # Exact reference half-turn cadence (eps = 0): ln 6 aliases, ln 14 stays conditioned.
        s6_0 = [k * b6 * math.pi / ref for k in range(n)]
        s14_0 = [k * b14 * math.pi / ref for k in range(n)]
        self.assertAlmostEqual(gram_participation(s6_0), 3.0, places=12)
        self.assertAlmostEqual(two_time_det(s6_0[0], s6_0[1]), 0.0, places=12)
        self.assertGreater(gram_participation(s14_0), 3.55)
        self.assertGreater(abs(two_time_det(s14_0[0], s14_0[1])), 0.99)

        # Shared detuned cadence relative to ln 2 + ln 3: ln 6 stays near-aliased, ln 14 does not.
        dt_ref = math.pi * (1.0 + eps) / ref
        s6 = [k * b6 * dt_ref for k in range(n)]
        s14 = [k * b14 * dt_ref for k in range(n)]
        d6, d14 = gram_participation(s6), gram_participation(s14)
        self.assertAlmostEqual(d6, closed_form_participation(s6), places=12)
        self.assertAlmostEqual(d14, closed_form_participation(s14), places=12)
        self.assertLess(d6, 3.1)
        self.assertGreater(d14, 3.55)
        self.assertLess(abs(two_time_det(s6[0], s6[1])), 0.05)
        self.assertGreater(abs(two_time_det(s14[0], s14[1])), 0.99)

        # Matched self-detuning control: probing ln 14 at pi*(1+eps)/ln 14 reproduces ln 6 exactly.
        s14_matched = [k * b14 * (math.pi * (1.0 + eps) / b14) for k in range(n)]
        self.assertAlmostEqual(gram_participation(s14_matched), d6, places=12)
        self.assertAlmostEqual(
            abs(two_time_det(s14_matched[0], s14_matched[1])),
            abs(two_time_det(s6[0], s6[1])),
            places=12,
        )


    def test_dependent_drift_and_noise(self):
        state = (1., 2., 3., 4.)
        e = 0.0001
        for n in (1, 11, 1000):
            delta = math.log(2)/n
            for angle in (0.01, 0.2, math.pi/2, math.pi - .01):
                t = angle / delta
                r = reading(state, delta*t)
                noisy = r[:2] + (r[2] + e,)
                est = recover_state(reading(state,0.), 0., noisy, delta*t)
                self.assertAlmostEqual(abs(est[3]-state[3]), e / abs(math.sin(angle)), places=11)
            self.assertAlmostEqual(gram_participation([0., delta*(math.pi/(2*delta))]), 3.6)


if __name__ == "__main__":
    unittest.main()
