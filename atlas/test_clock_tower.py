"""Exhaustive checks for clock-tower blocks, deficit leaks, and D=0 rewiring."""
from itertools import permutations, product
import unittest


def block(f, n_max, s):
    seq = [s]
    for _ in range(n_max):
        seq.append(f[seq[-1]])
    return tuple(seq)


def history(f, disp, x, ticks):
    out = []
    for _ in range(ticks):
        out.append(disp[x])
        x = f[x]
    return tuple(out)


def cycle_lengths(f):
    seen, out = set(), []
    for x in range(len(f)):
        if x not in seen:
            c = 0
            while x not in seen:
                seen.add(x)
                x, c = f[x], c + 1
            out.append(c)
    return sorted(out)


class ClockTowerTest(unittest.TestCase):
    def check_system(self, f, disp, n_max, all_blocks=None):
        n, want = len(f), tuple(range(n_max + 1))
        if all_blocks is None:
            all_blocks = [block(f, n_max, s) for s in range(n)]
        blocks = [b for b in all_blocks if tuple(disp[x] for x in b) == want]
        starts = [b[0] for b in blocks]
        start_set = set(starts)
        covered = {x for b in blocks for x in b}
        self.assertEqual(len(covered), (n_max + 1) * len(starts))
        deficit = n - (n_max + 1) * len(starts)
        self.assertGreaterEqual(deficit, 0)
        leaks = [b[-1] for b in blocks if f[b[-1]] not in start_set]
        self.assertLessEqual(len(leaks), deficit)
        self.assertTrue(all(f[e] not in covered for e in leaks))
        rewired = []
        if deficit == 0:
            base = [history(f, disp, x, 2 * n) for x in range(n)]
            ends = [b[-1] for b in blocks]
            for perm in permutations(starts):
                g = list(f)
                for end, dst in zip(ends, perm):
                    g[end] = dst
                self.assertEqual(len(set(g)), n)
                self.assertEqual([history(g, disp, x, 2 * n) for x in range(n)], base)
                for s, dst in zip(starts, perm):
                    path = block(g, n_max + 1, s)
                    self.assertTrue(all(x not in start_set for x in path[1:-1]))
                    self.assertEqual(path[-1], dst)
                rewired.append((perm, tuple(g)))
        return deficit, len(leaks), rewired

    def test_exhaustive_small_systems(self):
        d0_cases = tight_leaks = 0
        for n_max in (1, 2):
            for n in range(1, 6):
                for f in permutations(range(n)):
                    all_blocks = [block(f, n_max, s) for s in range(n)]
                    for disp in product(range(n_max + 1), repeat=n):
                        d, leaks, _ = self.check_system(f, disp, n_max, all_blocks)
                        d0_cases += d == 0
                        tight_leaks += d > 0 and leaks == d
        self.assertGreater(d0_cases, 0)
        self.assertGreater(tight_leaks, 0)

    def test_nontrivial_n2_size6(self):
        f, disp = (4, 5, 3, 1, 2, 0), (0, 1, 2, 0, 1, 2)
        d, leaks, rewired = self.check_system(f, disp, 2)
        self.assertEqual((d, leaks, len(rewired)), (0, 0, 2))
        by_return = {perm: cycle_lengths(g) for perm, g in rewired}
        self.assertEqual(by_return, {(0, 3): [3, 3], (3, 0): [6]})


if __name__ == "__main__":
    unittest.main()
