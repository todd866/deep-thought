from itertools import combinations, accumulate
from math import comb
import unittest
from atlas.reader_matching import matching, steps, bin_counts


class ReaderMatching(unittest.TestCase):
    def test_all_words(self):
        total = 0
        for n in range(1, 9):
            for plus in combinations(range(2*n), n):
                word = [1 if i in plus else -1 for i in range(2*n)]
                pairs = matching(word)
                self.assertEqual(sorted(x for p in pairs for x in p), list(range(2*n)))
                self.assertTrue(all(word[i] != word[j] for i,j in pairs))
                self.assertFalse(any(i < k < j < l for i,j in pairs for k,l in pairs))
                for j, d in enumerate(steps(word)):
                    self.assertEqual(d % 2, 1)
                    self.assertLessEqual(d, 2*(j//2)+1)
                counts = bin_counts(word)
                self.assertEqual(sum(counts), 2*n)
                for k, hits in enumerate(accumulate(counts), 1):
                    self.assertGreaterEqual(hits, 2*k)
                total += 1
        self.assertEqual(total, sum(comb(2*n, n) for n in range(1,9)))

    def test_reflected_subcells_do_not_cross(self):
        for n in range(1, 7):
            for plus in combinations(range(2*n), n):
                word = [1 if i in plus else -1 for i in range(2*n)]
                chords = [(4*i+t, 4*j+3-t) for i,j in matching(word) for t in range(4)]
                self.assertFalse(any(i < k < j < l for i,j in chords for k,l in chords))
                for x in range(8*n):
                    # Arcs containing the gap immediately following x.
                    arcs = []
                    for i,j in chords:
                        start, length = (i,j-i) if j-i <= 4*n else (j,8*n-j+i)
                        offset = (x-start) % (8*n)
                        if offset < length:
                            arcs.append((-offset,length-offset))
                    self.assertTrue(all(a <= c and d <= b or c <= a and b <= d
                                        for a,b in arcs for c,d in arcs))

    def test_equality(self):
        for n in range(1, 50):
            self.assertEqual(bin_counts([1]*n+[-1]*n), [2]*n)

    def test_unbalanced(self):
        with self.assertRaises(ValueError):
            matching([1,1,-1])
