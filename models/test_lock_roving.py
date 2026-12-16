"""Controls for a serial attack on oscillator lock memories.

The attack uses one C1 compact step at a time.  It is checked against an
independent RK4 integration of theta' = u - g sin(2 theta).
"""
import itertools
import math
import unittest

PI = math.pi


def smooth_step(s):
    s = max(0.0, min(1.0, s))
    return PI * (3 * s * s - 2 * s * s * s)


def smooth_speed(s, length, sign=1.0):
    s = max(0.0, min(1.0, s))
    return sign * 6 * PI * s * (1 - s) / length


def pulse(local_time, length, gain, source=0.0, target=PI):
    """Residual drive that follows the lifted path exactly."""
    if local_time <= 0 or local_time >= length or target == source:
        return 0.0
    s = local_time / length
    sign = 1.0 if target > source else -1.0
    phase = source + sign * smooth_step(s)
    return smooth_speed(s, length, sign) + gain * math.sin(2 * phase)


def integrate(theta, duration, drive, gain, steps):
    dt = duration / steps
    t = 0.0
    for _ in range(steps):
        def field(x, y):
            return drive(x) - gain * math.sin(2 * y)
        k1 = field(t, theta)
        k2 = field(t + dt / 2, theta + dt * k1 / 2)
        k3 = field(t + dt / 2, theta + dt * k2 / 2)
        k4 = field(t + dt, theta + dt * k3)
        theta += dt * (k1 + 2 * k2 + 2 * k3 + k4) / 6
        t += dt
    return theta


def slot_length(gain, epsilon):
    return 2 * PI / (epsilon - gain)


def serial_attack(count, gain, epsilon):
    length = slot_length(gain, epsilon)
    return count * length, length


class LockRovingTests(unittest.TestCase):
    def test_compact_step_is_continuous_and_bounded(self):
        gain, epsilon = 0.2, 0.8
        length = slot_length(gain, epsilon)
        values = [pulse(j * length / 400, length, gain) for j in range(401)]
        self.assertAlmostEqual(values[0], 0.0, places=14)
        self.assertAlmostEqual(values[-1], 0.0, places=14)
        self.assertLessEqual(max(abs(v) for v in values), epsilon)
        # The first derivative also vanishes at both slot boundaries.
        self.assertAlmostEqual(smooth_speed(0, length), 0.0, places=14)
        self.assertAlmostEqual(smooth_speed(1, length), 0.0, places=14)

    def test_serial_attack_reaches_the_same_lifted_state_as_111(self):
        epsilon = 0.8
        for count, gain in ((3, 0.2), (4, 0.2), (8, 0.1), (8, 0.25)):
            total, length = serial_attack(count, gain, epsilon)
            # Integrate each coordinate across the same clock, including
            # all idle slots before and after its scheduled turn.
            for channel in range(count):
                def drive(t):
                    return pulse(t - channel * length, length, gain)
                moved = integrate(0, total, drive, gain, 360*count)
                still = integrate(PI, total, lambda _: 0, gain, 360*count)
                self.assertLess(abs(moved-still), 2e-8)
                self.assertGreater(abs(moved), 3.14)

    def test_fixed_weak_sets_vs_mobile_disturbances(self):
        for n in range(1, 7):
            for strong in range(n+1):
                for faults in range(n+1):
                    words = list(itertools.product((0, 1), repeat=n))

                    def received(word):
                        return {z for z in words if word[:strong] == z[:strong]
                                and sum(a != b for a, b in zip(word, z)) <= faults}

                    # By XOR symmetry it suffices to fix one input to zero.
                    ball = received(words[0])
                    for b in words:
                        self.assertEqual(bool(ball & received(b)),
                                         not any(b[:strong]) and sum(b) <= 2*faults)

    def test_only_one_channel_is_driven_at_any_instant(self):
        count, gain, epsilon = 8, 0.1, 0.8
        length = slot_length(gain, epsilon)
        for sample in range(401):
            time = count * length * sample / 400
            signals = [abs(pulse(time-i*length, length, gain)) for i in range(count)]
            self.assertLessEqual(sum(x > 1e-13 for x in signals), 1)
            self.assertLessEqual(sum(signals), epsilon)

    def test_static_fixed_target_takes_all_channels_at_once(self):
        count, gain, epsilon = 8, 0.1, 0.8
        length = slot_length(gain, epsilon)
        # A simultaneous fixed-target attack has the same per-channel bound,
        # but its instantaneous support is count instead of one.
        support = sum(abs(pulse(length / 2, length, gain)) > 0 for _ in range(count))
        self.assertEqual(support, count)
        serial_time, _ = serial_attack(count, gain, epsilon)
        self.assertGreater(serial_time, length)

    def test_unequal_gain_allocation_changes_the_schedule(self):
        gains = (0.1, 0.2, 0.3, 0.4)
        epsilon = 0.8
        lengths = [slot_length(g, epsilon) for g in gains]
        self.assertLess(lengths[0], lengths[-1])
        for gain, length in zip(gains, lengths):
            peak = max(abs(pulse(j * length / 400, length, gain)) for j in range(401))
            self.assertLessEqual(peak, epsilon)

    def test_reflected_step_returns_pi_to_zero(self):
        gain, epsilon = 0.2, 0.8
        length = slot_length(gain, epsilon)
        value = integrate(PI, length,
                          lambda t: pulse(t, length, gain, PI, 0.0), gain, 320)
        self.assertLess(abs(value), 2e-8)


if __name__ == "__main__":
    unittest.main()
