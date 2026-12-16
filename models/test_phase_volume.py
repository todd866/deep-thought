"""Exact mass and stability checks, plus a separate direct sampling control."""
from fractions import Fraction as F
from itertools import product
from random import Random
import unittest

if __package__:
    from .phase_phrase import profiles, scores
    from .phase_volume import census, obstruction_tails, removable, volume
else:
    from phase_phrase import profiles, scores
    from phase_volume import census, obstruction_tails, removable, volume


def sample(n):
    """Use physical initial phases and reference masks, without slab geometry."""
    rng = Random(731)
    q = 2**53
    masks = [[0]*3 for _ in range(9)]
    for idx, seed in enumerate(product(range(3), repeat=4)):
        v = list(seed)
        for row in masks:
            v = v[1:]+[sum(v)%3]
            row[(8*v[-1])%3] |= 1 << idx
    counts = [0]*10
    for _ in range(n):
        x = [rng.randrange(q) for _ in range(4)]
        misses = []
        union = 0
        for row in masks:
            x = x[1:]+[sum(x)%q]
            # At scaled phase j/3 all three symbols pass, otherwise one fails.
            j, r = divmod(24*x[-1], q)
            miss = row[(j+2)%3] if r else 0
            misses.append(miss)
            union |= miss
        if union == 2**81-1:
            count = 0
            for i in range(9):
                others = 0
                for j in range(9):
                    if i != j:
                        others |= misses[j]
                count += others != union
            counts[count] += 1
    return counts


class VolumeTests(unittest.TestCase):
    def test_partition(self):
        self.assertEqual([volume((i,)) for i in range(4)],
                         [F(v, 24) for v in (1, 11, 11, 1)])
        self.assertEqual(sum(volume(d) for d in product(range(4), repeat=5)), 1)

    def test_masses(self):
        cases = list(census())
        masses = {d: m for _, _, d, m in cases}
        self.assertEqual(len(masses), 10)
        for t, sphere, d, m in cases:
            self.assertEqual(len(removable(t)), 9 if sphere else 8)
            self.assertEqual(masses[tuple(3-i for i in d)], m)
        self.assertEqual(sum(masses.values()), F(30077, 241920))
        self.assertEqual(sum(m for _, s, _, m in cases if s), F(197, 241920))

    def test_exceptional_entry(self):
        tails = list(obstruction_tails())
        self.assertEqual(len(tails), 16)
        self.assertEqual(sum(s for _, s in tails), 4)
        for tail, sphere in tails:
            self.assertEqual(set(range(9))-removable(tail), set() if sphere else {2})

    def test_boundary_cone(self):
        # Third insertion exactly on a third after scaling. All symbols pass it.
        x = [F(i, 32) for i in (1, 2, 29, 1)]
        rows = [e for e, _ in profiles(x, 8, 9)]
        self.assertTrue(all(e[2] <= F(1, 24) for e in rows))
        self.assertEqual([i+1 for i in range(9)
                          if min(max(e[:i]+e[i+1:]) for e in rows) > F(1, 24)], [3])

    def test_first_wall(self):
        x = [F(v, 160) for v in (1, 13, 13, 140)]
        for delta in (F(1, 55841), F(1, 55840)):
            best, _ = min(scores([v-delta for v in x], 8, 9))
            self.assertEqual(best <= F(1, 24), delta == F(1, 55840))


if __name__ == "__main__":
    print(sample(100000))
