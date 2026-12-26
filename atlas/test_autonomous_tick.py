import math
import unittest


def step_coupled(x, b, n, z):
    y = (x + b * z) % n
    return y, b ^ (y == 0)


class TestTickPauseDynamics(unittest.TestCase):
    def test_autonomous_phase_rules(self):
        for n in range(2, 10):
            for z in range(1, n):
                rev_count = 0
                for mask in range(1 << n):
                    f = [(mask >> x) & 1 for x in range(n)]
                    imgs = {(x + z * f[x]) % n for x in range(n)}
                    reversible = len(imgs) == n
                    orbit_const = all(f[x] == f[(x + z) % n] for x in range(n))
                    self.assertEqual(reversible, orbit_const)
                    rev_count += reversible
                self.assertEqual(rev_count, 2 ** math.gcd(n, z))

    def test_reversible_coupled_map(self):
        for n in range(2, 26):
            for z in range(1, n):
                states = {(x, b) for x in range(n) for b in (0, 1)}
                imgs = {step_coupled(x, b, n, z) for x, b in states}
                self.assertEqual(imgs, states)
                for y, b2 in states:
                    b = b2 ^ (y == 0)
                    x = (y - b * z) % n
                    self.assertEqual(step_coupled(x, b, n, z), (y, b2))

                p = n // math.gcd(n, z)
                state = (0, 1)
                seen, cmds = [], []
                for _ in range(p + 1):
                    seen.append(state)
                    cmds.append(state[1])
                    state = step_coupled(*state, n, z)
                self.assertEqual(state, (0, 1))
                self.assertEqual(len(set(seen)), p + 1)
                self.assertEqual(cmds, [1] * p + [0])
                self.assertEqual(step_coupled(z, 0, n, z), (z, 0))


    def test_whole_archive(self):
        if __package__:
            from .test_silent_counter import build_words, apply_word, subseq_dp
        else:
            from test_silent_counter import build_words, apply_word, subseq_dp
        for n, r, depth in ((15, 4, 2), (15, 11, 3), (7, 2, 2), (8, 3, 2)):
            z = pow(r-1, depth, n)
            tick, pause = build_words(n, r, depth)
            states = [(z, 1), (z, 0)]
            archives = [None, None]
            diverged = False
            for _ in range(2*(n//math.gcd(z, n)+1)):
                for i, (x, b) in enumerate(states):
                    command = tick if b else pause
                    states[i] = step_coupled(x, b, n, z)
                    self.assertEqual(states[i][0], apply_word(command, x, n, r))
                    archives[i] = subseq_dp(command, depth, archives[i])
                self.assertEqual(*archives)
                diverged |= states[0][0] != states[1][0]
            self.assertTrue(diverged)
            self.assertEqual(states, [(z, 1), (z, 0)])


if __name__ == "__main__":
    unittest.main()
