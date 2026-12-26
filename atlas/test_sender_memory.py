import unittest
from collections import Counter


def schedule(t):
    return int(t > 0 and (t & (t-1)) == 0)


def coupled(p):
    capacity = (p+2)//3
    counts = Counter()
    cycle = []
    x = 0
    for t in range(2*p+4):
        phase = t % 4
        cycle.append((counts[x, phase], x, phase))
        counts[x, phase] += 1
        x ^= schedule(t)
    assert x == 0 and max(counts.values()) == capacity
    perm = dict(zip(cycle, cycle[1:] + cycle[:1]))
    unused = [[(i, bit, h) for bit in (0,1)
               for i in range(counts[bit,h], capacity)] for h in range(4)]
    for h in range(4):
        perm.update(zip(unused[h], unused[(h+1)%4]))
    return perm


class CoupledTest(unittest.TestCase):
    def test_entire_permutation(self):
        for k in range(1, 8):
            p = 4**k
            m = (p+2)//3
            perm = coupled(p)
            self.assertEqual(len(perm), 8*m)
            self.assertEqual(set(perm), set(perm.values()))
            for (i,x,h), (j,u,g) in perm.items():
                self.assertEqual(g, (h+1)%4)
                self.assertTrue(0 <= i < m and x in (0,1))
            state = (0,0,0)
            seen = Counter()
            for t in range(2*p+4):
                _, x, h = state
                if t <= 2*p:
                    seen[x,h] += 1
                state = perm[state]
                self.assertEqual(x ^ state[1], schedule(t))
            self.assertEqual(state, (0,0,0))
            self.assertEqual(seen[1,2], m)
            self.assertEqual(max(seen.values()), m)

    def test_independent_constructions(self):
        for k in range(2, 15):
            p = 2**k
            for cycle in (False, True):
                n = 2*p-1 if cycle else p+2
                state = 0
                for t in range(2*p):
                    self.assertEqual(schedule(state), schedule(t))
                    state = (state+1)%n if cycle else min(state+1, n-1)


def min_det_replay(word: tuple) -> tuple[int, int, int]:
    """Return (min_size, transient_mu, cycle_period) via suffix comparison."""
    n = len(word)
    for m in range(1, n + 1):
        rem = n - m
        if rem == 0:
            return m, m - 1, 1
        suf = word[m:]
        first = suf[0]
        for mu in range(m):
            if word[mu] == first and word[mu : mu + rem] == suf:
                return m, mu, m - mu
    raise AssertionError("unreachable")


def min_rev_replay(word: tuple) -> int:
    """Return minimum pure-cycle size via suffix comparison."""
    n = len(word)
    for p in range(1, n + 1):
        if word[: n - p] == word[p:]:
            return p
    raise AssertionError("unreachable")


class ReplayMinimumTest(unittest.TestCase):
    def test_suffix_search(self):
        pulses = tuple(schedule(t) for t in range(512))
        x = 0
        visible = [(x, 0)]
        for t, pulse in enumerate(pulses):
            x ^= pulse
            visible.append((x, (t+1)%4))
        self.assertEqual(min_det_replay(pulses), (258, 257, 1))
        self.assertEqual(min_rev_replay(pulses), 511)
        self.assertEqual(min_det_replay(tuple(visible)), (261, 257, 4))
        self.assertEqual(min_rev_replay(tuple(visible)), 513)
        counts = Counter(visible[:261])
        self.assertEqual(max(counts.values()), 44)
        self.assertEqual(visible[257:261], visible[261:265])
        self.assertTrue(all(visible[t] == visible[257+(t-257)%4]
                            for t in range(261, 513)))


if __name__ == "__main__":
    unittest.main()
