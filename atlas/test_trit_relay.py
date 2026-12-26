from collections import Counter
from itertools import combinations, product, permutations
import unittest


def step(s, cut=None):
    return ((s[0]+1)%3,) + tuple((x+1)%3 if i != cut and s[i] == 2 else 2-x
                                for i, x in enumerate(s[1:]))


def cycle(k, cut=None):
    x = (0,)*k
    orbit = {}
    while x not in orbit:
        orbit[x] = len(orbit)
        x = step(x, cut)
    assert orbit[x] == 0
    return list(orbit)


def closed(edges):
    return [m for m in range(32) if all(not m>>j & 1 or m>>i & 1 for i,j in edges)]


def depth(rule):
    # Lift one cell at a time. The new cell must cycle through all three
    # states under the permutation induced by one period of its predecessor.
    track = [0,1,2]
    for k in range(2,10):
        next_track = []
        x = 0
        for _ in range(3):
            for a in track:
                next_track.append(x)
                x = rule[a][x]
            if x == 0 and len(next_track) < 3*len(track):
                return k-1
        assert x == 0
        track = next_track
    return 9


class TritRelay(unittest.TestCase):
    def test_cycles(self):
        for k in range(1,10):
            self.assertEqual(len(cycle(k)), 3**k)
        for i in range(4):
            self.assertLess(len(cycle(5, i)), 243)

    def test_gaps(self):
        orbit = cycle(5)
        for t in range(243):
            self.assertEqual({orbit[(t+2*i+1)%243] for i in range(243)}, set(orbit))

    def test_graphs(self):
        edges = list(permutations(range(5), 2))
        for k in range(5):
            count = 0
            for E in combinations(edges, k):
                blocks = closed(E)
                if all(a&b in (a,b) for a,b in combinations(blocks,2)):
                    count += 1
                    self.assertTrue(any(set(E) == set(zip(p,p[1:])) for p in permutations(range(5))))
            self.assertEqual(count, 120 if k == 4 else 0)

    def test_rules(self):
        self.assertEqual(Counter(depth(r) for r in product(permutations(range(3)),repeat=3)),
                         {1:144, 2:33, 3:9, 4:6, 5:6, 9:18})

    def test_drift_at_returns(self):
        # Units are half-turns. Zero remainder makes the hidden sine coefficient zero.
        for k in range(1, 10):
            period = len(cycle(k))
            for q in range(12):
                with self.subTest(k=k, q=q):
                    self.assertEqual(period % (3**q) != 0, k < q)
                    if k >= q:
                        self.assertTrue(all((j * period) % (3**q) == 0 for j in range(20)))


if __name__ == '__main__':
    unittest.main()
