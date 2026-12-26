from collections import Counter
from itertools import product
from math import gcd
import unittest
from atlas.lock_flex import frame, read
from atlas.lock_frame import length


class Flex(unittest.TestCase):
    def test_cuts(self):
        size = length(2, 1)+6
        for offsets in product((-1, 0, 1), repeat=3):
            frames = [frame(2, [i], d) for i,d in enumerate(offsets)]
            stream = ''.join(frames)
            for cut in range(len(frames[0])):
                bits = stream[cut:cut+2*size-1]
                want = []
                j = -cut
                for i, w in enumerate(frames):
                    if 0 <= j and j+len(w) <= len(bits):
                        want.append((j, (i,), offsets[i]))
                    j += len(w)
                self.assertTrue(want)
                self.assertEqual(read(bits, 2, 1), ('forward', want))
                self.assertEqual(read(bits[::-1], 2, 1), ('reverse', want))

    def test_balance(self):
        for n in range(2, 12):
            base = length(n, 2)+5
            self.assertEqual(gcd(base-1, base), 1)
            total = Counter()
            for slip in (-1, 0, 0, 1):
                w = frame(n, [1, 0], slip)
                self.assertEqual(len(w)-5*w.count('0'), slip)
                total.update((w+'01')[i:i+3] for i in range(len(w)))
            self.assertEqual(total, {'111':8*base//5, '110':4*base//5,
                                     '011':4*base//5, '101':4*base//5})

    def test_phase(self):
        for w in ('01111', '0111011111', frame(3, [1], 0)):
            phases = []
            for i in range(len(w)):
                cycle = w[i:]+w[:i]
                phases.append(-max(j-5*cycle[:j].count('0')
                                   for j in range(len(w))) % 5)
            self.assertTrue(all((v-u)%5 == 1 for u,v in zip(phases, phases[1:]+phases[:1])))
