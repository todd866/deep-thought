"""Independent controls for gain budgets in phase-lock memories.

The tests use only a small RK4 integrator.  A command is an initial phase in
the basin around 0 or pi, while u(t) is a bounded time-dependent drive.
"""
import itertools
import math
import unittest

PI = math.pi
SAFE = PI / 4


def rhs(theta, t, gain, drive):
    return drive(t) - gain * math.sin(2 * theta)


def integrate(theta, gain, drive, duration, steps=180, trace=None):
    return rk4(theta, lambda x, t: rhs(x, t, gain, drive), duration, steps, trace)


def rk4(theta, speed, duration, steps, trace):
    dt = duration / steps
    t = 0.0
    for _ in range(steps):
        k1 = speed(theta, t)
        k2 = speed(theta + dt * k1 / 2, t + dt / 2)
        k3 = speed(theta + dt * k2 / 2, t + dt / 2)
        k4 = speed(theta + dt * k3, t + dt)
        theta += dt * (k1 + 2 * k2 + 2 * k3 + k4) / 6
        t += dt
        if trace is not None:
            trace.append(theta)
    return theta


def distance_to_command(theta, command):
    # A half-turn is a bit flip. Only full turns represent the same phase.
    return abs(math.remainder(theta - command, math.tau))


def varying_drive(i, amplitude):
    # Smooth and bounded, with a different phase and frequency per bank cell.
    return lambda t: amplitude * (0.55 * math.sin((i + 1) * t + 0.17 * i)
                                 + 0.45 * math.cos((i + 2) * t - 0.11 * i))


def sharp_phi(gain, t):
    """The exact equality benchmark supplied by the lock model."""
    return PI / 4 - math.atan(1 / (1 + 2 * gain * t))


class LockBudgetTests(unittest.TestCase):
    def test_flip_is_visible(self):
        self.assertEqual(distance_to_command(PI, 0), PI)
        self.assertEqual(distance_to_command(math.tau, 0), 0)

    def test_relative_phases_identify_complementary_pairs(self):
        for n in (1, 4, 8):
            groups = {}
            for word in itertools.product((0, 1), repeat=n):
                label = tuple(bit ^ word[0] for bit in word[1:])
                groups.setdefault(label, []).append(word)
                for rotation in (0, 0.5, PI, 83.4):
                    x = [rotation + bit*PI for bit in word]
                    value = tuple(int(math.cos(t)*math.cos(x[0]) +
                                      math.sin(t)*math.sin(x[0]) < 0) for t in x[1:])
                    self.assertEqual(value, label)
            self.assertEqual(len(groups), 2**(n-1))
            for first, second in groups.values():
                self.assertEqual(tuple(1-bit for bit in first), second)

    def test_single_frame_threshold(self):
        # At either endpoint of the independent angular error intervals,
        # the same/opposite decision is correct just below pi/4.
        words = list(itertools.product((0, 1), repeat=5))
        for b in words:
            for signs in itertools.product((-1, 1), repeat=len(b)):
                x = [bit*PI + 1.8 + s*(SAFE - 1e-6) for bit, s in zip(b, signs)]
                self.assertEqual(tuple(int(math.cos(t-x[0]) < 0) for t in x),
                                 tuple(bit ^ b[0] for bit in b))
            # At equality exhibit a common circular observation for every
            # pair using two different global rotations and opposite errors.
            for c in words:
                for left, right in zip(b, c):
                    u = -SAFE if left == right else SAFE
                    x = left*PI + SAFE + u
                    y = right*PI - SAFE - u
                    self.assertLess(distance_to_command(x, y), 1e-12)

    def test_reference_cancels_large_shared_velocity(self):
        for i, bit in enumerate((0, 1, 1, 0)):
            gain = 0.25
            drift = varying_drive(i, 0.23)
            ref = lambda t: 25*t + 3*math.sin(2*t)

            # Integrate the absolute data angle with the moving reference.
            # Use a separate calculation of the relative equation as oracle.
            def speed(theta, t):
                return 25 + 6*math.cos(2*t) + rhs(theta-ref(t), t, gain, drift)

            trace = []
            theta = rk4(bit*PI, speed, 10, 5000, trace)
            for tick, value in enumerate(trace, 1):
                self.assertLess(distance_to_command(value-ref(0.002*tick), bit*PI), SAFE)
            relative = integrate(bit*PI, gain, drift, 10, steps=5000)
            self.assertAlmostEqual(theta-ref(10), relative, places=8)

    def test_multibit_banks_stay_in_the_safe_intervals(self):
        # The channels are independent, so integrate each bit value once
        # per coordinate. Inspect every step and then decode all words.
        for d in (4, 8):
            for gains in ([1/d]*d, [0.4]+[0.6/(d-1)]*(d-1), [0.25]*d):
                traces = {}
                for i, gain in enumerate(gains):
                    drive = varying_drive(i, min(gains))
                    for bit in (0, 1):
                        trajectory = []
                        initial = PI*bit + (-1)**i*0.97*SAFE
                        integrate(initial, gain, drive, 16, steps=600, trace=trajectory)
                        worst = max(distance_to_command(y, bit*PI) for y in trajectory)
                        self.assertLess(worst, SAFE)
                        traces[i, bit] = trajectory
                for word in itertools.product((0, 1), repeat=d):
                    for tick in (0, 100, 300, 599):
                        read = tuple(int(math.cos(traces[i, b][tick]) < 0)
                                     for i, b in enumerate(word))
                        self.assertEqual(read, word)

    def test_equality_benchmark_is_sharp_and_monotone(self):
        for gain in (0.125, 0.25, 1.0):
            values = [sharp_phi(gain, t) for t in (0, 0.1, 1, 7, 100)]
            self.assertAlmostEqual(values[0], 0.0, places=15)
            self.assertTrue(all(0 <= a < b < SAFE for a, b in zip(values, values[1:])))
            for t in (0.01, 0.2, 1, 3, 20):
                observed = integrate(0.0, gain, lambda _: gain, t, steps=2000)
                self.assertAlmostEqual(observed, sharp_phi(gain, t), places=8)
                equivalent = math.atan(gain * t / (1 + gain * t))
                self.assertAlmostEqual(sharp_phi(gain, t), equivalent, places=15)
                # Differentiate the exact equality in its rational tangent
                # coordinate and check the finite-difference trajectory.
                h = 1e-6
                numerical = (sharp_phi(gain, t + h) - sharp_phi(gain, t - h)) / (2 * h)
                q = gain * t / (1 + gain * t)
                exact_rate = gain / ((1 + gain * t) ** 2 * (1 + q * q))
                self.assertAlmostEqual(numerical, exact_rate, places=9)

    def test_above_threshold_drive_reaches_the_other_command(self):
        # u(t)=v+g sin(2vt) makes theta(t)=vt an exact solution.  The
        # adversary cancels the restoring term, so the phase reaches pi.
        # With total budget 1, the eight-cell bank can be defeated at
        # amplitude 0.2, even though the four-cell bank survives it.
        for gain, amplitude in ((1/8, 0.2), (0.6/7, 0.1), (0.25, 0.3)):
            v = amplitude - gain
            arrival = PI/v
            drive = lambda t: v + gain*math.sin(2*v*t)
            self.assertAlmostEqual(drive(arrival/4), amplitude)
            moved = integrate(0.0, gain, drive, arrival, steps=3200)
            still = integrate(PI, gain, lambda _: 0, arrival, steps=3200)
            self.assertLess(distance_to_command(moved, still), 2e-6)
            self.assertGreater(distance_to_command(moved, 0.0), 3.14)

    def test_budget_changes_the_protected_drive_range(self):
        # Same disturbance and duration, with and without extra budget.
        for d, total_gain, locked in ((4, 1, True), (8, 1, False), (8, 2, True)):
            gain = total_gain/d
            trace = []
            integrate(0, gain, lambda _: 0.2, 35, steps=1400, trace=trace)
            self.assertEqual(max(trace) <= SAFE, locked)
            self.assertEqual(all(math.cos(y) > 0 for y in trace), locked)


if __name__ == "__main__":
    unittest.main()
