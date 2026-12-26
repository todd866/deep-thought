from collections import Counter
from fractions import Fraction as F
import unittest
from atlas.phase_tower import level, selected, wraps, records, channel
from atlas.lock_frame import length

PRIMES = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]


class Tower(unittest.TestCase):
    def test_local_address(self):
        tags = [level(j)%2 for j in range(1, 32769)]
        for i in range(12):
            for j in range(len(tags)-(7 << i)):
                self.assertEqual(selected(tags, j, i), level(j+1) == i)

    def test_prime_events(self):
        w = length(2, 3)
        stream = ''.join(records(PRIMES, [i%3 for i in range(1024)]))
        self.assertEqual(Counter((stream+'01')[j:j+3] for j in range(len(stream))),
                         {'011':13312, '110':13312, '101':13312, '111':26624})
        clip = stream[17:-12]
        for i, p in enumerate(PRIMES[:7]):
            f, events = channel(clip, i)
            self.assertEqual(f, 'forward')
            self.assertEqual(channel(clip[::-1], i), ('reverse', events))
            self.assertTrue(events)
            for offset, bit in events:
                j = (offset+17)//w+1
                self.assertEqual(level(j), i)
                t = j >> (i+1)
                self.assertEqual(bit, wraps(p,t+1)-wraps(p,t))

    def test_count_bound(self):
        for p in PRIMES[:5]:
            # Exact floors enclose the irrational slope, never use floating logs.
            lo = F(wraps(p, 4096), 4096)
            for t in (0, 13, 59):
                for n in range(1, 240):
                    k = (n+7)//13
                    hits = wraps(p, t+k)-wraps(p, t)
                    for slope in (lo, lo+F(1,4096)):
                        self.assertLess(abs(hits-F(n,13)*slope), 2)
