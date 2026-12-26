"""Exhaust the competing playback likelihoods using integer word weights."""
from collections import Counter
from itertools import product
import unittest


class Arrow(unittest.TestCase):
    def test_optimum(self):
        for n in range(1, 8):
            fw = Counter()
            bw = Counter()
            for w in product((0, 1), repeat=2*n):
                frames = tuple(zip(w, w[1:]))
                weight = 3**w.count(0)
                fw[frames] += weight
                bw[frames[::-1]] += weight
                compatible = all(x[0] == y[1] for x, y in zip(frames, frames[1:]))
                self.assertEqual(compatible, frames == frames[::-1])
            self.assertEqual(len(fw.keys() & bw.keys()), 4)
            tie = sum((fw & bw).values())
            self.assertEqual(tie, (3**n+1)**2)
            best = sum((fw | bw).values())
            self.assertEqual(best, 2*4**(2*n)-tie)
            self.assertTrue(all(fw[w] == bw[tuple((b, a) for a, b in w)] for w in fw))


if __name__ == '__main__':
    unittest.main()
