from itertools import product
import unittest
from atlas.phase_tower import level, wraps
from atlas.tower_count import count, dyadic

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def rotation(p, n):
    # Start at each left endpoint frac(-j*alpha). Since p is odd above
    # one, nonzero integer multiples of log2(p) cannot be integral.
    def floor(t):
        return wraps(p, t) if t >= 0 else -1-wraps(p, -t)
    return {tuple(floor(i+1-j)-floor(i-j) for i in range(n))
            for j in range(n+1)}


def direct(n):
    words = set()
    stride = 1 << (n-1).bit_length()
    # The only possible level >= log2(stride) occurs once at most.
    # Two successive multiples of stride represent both tag parities.
    for start in range(1, 2*stride+1):
        levels = [level(i) for i in range(start, start+n)]
        keys = sorted(set(levels))
        for parts in product(*(rotation(PRIMES[i], levels.count(i)) for i in keys)):
            streams = dict(zip(keys, map(iter, parts)))
            words.add(bytes(2*(i%2)+next(streams[i]) for i in levels))
    return len(words)


class TowerCount(unittest.TestCase):
    def test_independent_enumeration(self):
        for n in range(1, 14):
            self.assertEqual(direct(n), count(n), n)

    def test_cuts(self):
        for p in PRIMES:
            for n in range(1, 30):
                self.assertEqual(len(rotation(p, n)), n+1)

    def test_growth(self):
        for k in range(1, 81):
            self.assertEqual(count(2**k), dyadic(k))
            self.assertEqual(dyadic(k+1), 2*(2**k+1)*dyadic(k))
        self.assertEqual(count(1024), 514400511971174400)
