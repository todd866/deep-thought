import itertools
import math
import unittest


def compose_perms(perms):
    comp = list(range(len(perms[0])))
    for perm in perms:
        comp = [perm[s] for s in comp]
    return tuple(comp)


def cycle_len(perm, start=0):
    cur = perm[start]
    steps = 1
    while cur != start:
        cur = perm[cur]
        steps += 1
    return steps


def first_collision(perms, p, start=0):
    d = len(perms)
    seen = set()
    state = start
    t = 0
    while True:
        obs = (t % p, state)
        if obs in seen:
            return t
        seen.add(obs)
        state = perms[t % d][state]
        t += 1


def wrap_pulse_writer(m, p):
    identity = tuple(range(m))
    cycle = tuple((s + 1) % m for s in range(m))
    return (identity,) * (p - 1) + (cycle,)


class TestFiniteReversibleWriter(unittest.TestCase):
    def test_resonant_period(self):
        p = 60
        for m in range(1, 7):
            self.assertEqual(first_collision(wrap_pulse_writer(m, 1), p), p)
        self.assertEqual(first_collision(wrap_pulse_writer(7, 1), p), 420)
        self.assertEqual(first_collision(wrap_pulse_writer(2, p), p), 120)

    def test_ternary_counter(self):
        for d in (1, 3, 9, 27, 81):
            self.assertEqual(first_collision(wrap_pulse_writer(3, d), 243), 243)
        self.assertEqual(first_collision(wrap_pulse_writer(3, 243), 243), 729)
        self.assertEqual(first_collision(wrap_pulse_writer(4, 1), 243), 972)

    def test_exhaustive_horizon_and_wrap_pulse_comparison(self):
        max_horizons = {}
        for m in range(1, 5):
            all_perms = list(itertools.permutations(range(m)))
            for d in range(1, 4):
                ps = list(range(d, 13, d))
                best = {p: 0 for p in ps}

                for writer in itertools.product(all_perms, repeat=d):
                    r = cycle_len(compose_perms(writer), start=0)
                    for p in ps:
                        observed = first_collision(writer, p, start=0)
                        expected = p * r // math.gcd(r, p // d)
                        self.assertEqual(observed, expected)
                        if observed > best[p]:
                            best[p] = observed

                for p in ps:
                    max_horizons[(d, m, p)] = best[p]
                    expected_max = max(
                        p * r // math.gcd(r, p // d) for r in range(1, m + 1)
                    )
                    self.assertEqual(best[p], expected_max)

                    wrap_horizon = first_collision(wrap_pulse_writer(m, p), p, start=0)
                    self.assertEqual(wrap_horizon, p * m)
                    self.assertLessEqual(best[p], wrap_horizon)
                    if math.gcd(m, p // d) == 1:
                        self.assertEqual(best[p], wrap_horizon)
                    else:
                        self.assertLess(best[p], wrap_horizon)

        self.assertEqual(max_horizons[(1, 4, 4)], 12)
        self.assertEqual(max_horizons[(2, 3, 12)], 12)


if __name__ == "__main__":
    unittest.main()
