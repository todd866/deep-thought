"""Independent checks for phase-tower age readout and finite-window odd-period obstruction."""
from itertools import product
from math import gcd, lcm, prod
from random import Random
import unittest


def modulus(i):
    return 2 * i + 3


def drift(i):
    return 1 + (i % 2)


def tower_coord(t, k, i):
    if not (0 <= k <= t):
        raise ValueError(f"unreachable (t={t}, k={k})")
    return (drift(i) * t + k) % modulus(i)


def tower_window(t, k, indices):
    return tuple(tower_coord(t, k, i) for i in indices)


def step_window(state, indices, bit):
    return tuple((x + drift(i) + bit) % modulus(i) for x, i in zip(state, indices))


def readout_horizon(a, b):
    """Recover (t, k) from coordinates 2H and 2H+1 for 0 <= k <= t <= H."""
    return b - a, 2 * a - b


def recover_drive(parities):
    """Recover binary drive bits from the cumulative count parity sequence."""
    return tuple(prev ^ cur for prev, cur in zip((0,) + tuple(parities), parities))


class OrbitAgeTest(unittest.TestCase):
    def test_step_dynamics_match_closed_form(self):
        indices = tuple(range(16))
        for length in range(7):
            for word in product((0, 1), repeat=length):
                state = (0,) * len(indices)
                k = 0
                self.assertEqual(state, tower_window(0, 0, indices))
                for t, bit in enumerate(word, 1):
                    state = step_window(state, indices, bit)
                    k += bit
                    self.assertEqual(state, tower_window(t, k, indices))

        rng = Random(401)
        wide = tuple(range(132))
        for word in (
            (0,) * 64,
            (1,) * 64,
            tuple(i % 2 for i in range(64)),
            tuple(rng.randrange(2) for _ in range(64)),
        ):
            state = (0,) * len(wide)
            k = 0
            for t, bit in enumerate(word, 1):
                state = step_window(state, wide, bit)
                k += bit
                self.assertEqual(state, tower_window(t, k, wide))

    def test_finite_horizon_exact_readout(self):
        for H in range(25):
            seen = set()
            for t in range(H + 1):
                for k in range(t + 1):
                    a = tower_coord(t, k, 2 * H)
                    b = tower_coord(t, k, 2 * H + 1)
                    self.assertEqual(a, t + k)
                    self.assertEqual(b, 2 * t + k)
                    self.assertLess(a, modulus(2 * H))
                    self.assertLess(b, modulus(2 * H + 1))
                    self.assertEqual(readout_horizon(a, b), (t, k))
                    self.assertEqual(k % 2, b % 2)
                    seen.add((a, b))
            self.assertEqual(len(seen), (H + 1) * (H + 2) // 2)

        rng = Random(402)
        for H in (50, 128, 500):
            samples = [
                (0, 0),
                (H, 0),
                (H, H),
                (H, H // 2),
                (H - 1, H - 1),
            ]
            for _ in range(40):
                t = rng.randrange(H + 1)
                k = rng.randrange(t + 1)
                samples.append((t, k))
            for t, k in samples:
                a = tower_coord(t, k, 2 * H)
                b = tower_coord(t, k, 2 * H + 1)
                self.assertEqual(readout_horizon(a, b), (t, k))
                self.assertEqual(k % 2, b % 2)

    def test_exhaustive_small_drive_recovery(self):
        for H in range(11):
            pair = (2 * H, 2 * H + 1)
            for length in range(H + 1):
                traces = set()
                for word in product((0, 1), repeat=length):
                    state = (0, 0)
                    parities = []
                    k = 0
                    for t, bit in enumerate(word, 1):
                        state = step_window(state, pair, bit)
                        k += bit
                        self.assertEqual(state, tower_window(t, k, pair))
                        t_hat, k_hat = readout_horizon(*state)
                        self.assertEqual((t_hat, k_hat), (t, k))
                        parity = k_hat % 2
                        self.assertEqual(parity, state[1] % 2)
                        parities.append(parity)
                    self.assertEqual(recover_drive(parities), word)
                    traces.add(tuple(parities))
                self.assertEqual(len(traces), 1 << length)

    def test_finite_window_odd_common_multiple_extensions(self):
        rng = Random(404)
        windows = [
            (0,),
            (1,),
            (0, 1),
            (0, 1, 2),
            (0, 1, 2, 3),
            (0, 1, 2, 3, 4),
            (2, 3),
            (4, 5),
            (6, 7),
            (0, 3, 6),  # periods 3, 9, 15 (non-coprime)
            (1, 6, 11),  # periods 5, 15, 25 (non-coprime)
            (0, 2, 4, 6),  # even indices only
            (1, 3, 5, 7),  # odd indices only
            (2, 5, 9, 14),
            (10, 11, 20, 21),
        ]
        for size in range(1, 7):
            for _ in range(5):
                windows.append(tuple(sorted(rng.sample(range(30), size))))

        exhaustive_starts = [(t, k) for t in range(10) for k in range(t + 1)]

        for indices in windows:
            periods = tuple(modulus(i) for i in indices)
            self.assertTrue(all(m % 2 == 1 for m in periods))
            m_lcm = lcm(*periods)
            m_prod = prod(periods)
            multiples = [m_lcm]
            if m_prod != m_lcm:
                multiples.append(m_prod)
            multiples.append(3 * m_lcm)

            starts = list(exhaustive_starts)
            for _ in range(8):
                t = rng.randrange(1, 5000)
                k = rng.randrange(t + 1)
                starts.append((t, k))
            starts.append((m_lcm + 7, m_lcm // 2))

            for M in multiples:
                self.assertEqual(M % 2, 1)
                for m in periods:
                    self.assertEqual(M % m, 0)
                for t, k in starts:
                    base = tower_window(t, k, indices)
                    ext_zero = tower_window(t + M, k, indices)
                    ext_one = tower_window(t + M, k + M, indices)
                    self.assertEqual(ext_zero, base)
                    self.assertEqual(ext_one, base)
                    self.assertNotEqual(k % 2, (k + M) % 2)

            # Horizon pair windows have coprime consecutive odd periods and still collide at M.
            if len(indices) == 2 and indices[1] == indices[0] + 1 and indices[0] % 2 == 0:
                self.assertEqual(gcd(periods[0], periods[1]), 1)
                self.assertEqual(m_lcm, m_prod)

            # For small M, also verify explicit step-by-step 0^M and 1^M extensions.
            if m_lcm <= 400:
                for t, k in ((0, 0), (5, 2), (9, 9)):
                    base = tower_window(t, k, indices)
                    s0, s1 = base, base
                    for _ in range(m_lcm):
                        s0 = step_window(s0, indices, 0)
                        s1 = step_window(s1, indices, 1)
                    self.assertEqual(s0, base)
                    self.assertEqual(s1, base)
                    self.assertNotEqual(k % 2, (k + m_lcm) % 2)

            # Outside the window, a sufficiently large horizon pair distinguishes all three states.
            t0, k0 = 7, 3
            H = t0 + m_lcm
            pair = (2 * H, 2 * H + 1)
            self.assertEqual(readout_horizon(*tower_window(t0, k0, pair)), (t0, k0))
            self.assertEqual(
                readout_horizon(*tower_window(t0 + m_lcm, k0, pair)), (t0 + m_lcm, k0)
            )
            self.assertEqual(
                readout_horizon(*tower_window(t0 + m_lcm, k0 + m_lcm, pair)),
                (t0 + m_lcm, k0 + m_lcm),
            )
