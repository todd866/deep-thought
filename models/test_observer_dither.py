"""Exact joint laws of three threshold noise strata. Within each stratum add
independent Uniform[0,2) jitter. The low input is silent only in stratum 0.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import unittest


class DitherDesign(unittest.TestCase):
    def test_response_laws(self):
        levels = range(3)
        cases = [
            ([(i, i, i) for i in levels], F(2, 3), False),
            (list(product(levels, repeat=3)), F(23, 27), True),
            ([(i, j, (1-i-j) % 3) for i,j in product(levels, repeat=2)], F(5, 6), True),
            ([(i, j, (-i-j) % 3) for i,j in product(levels, repeat=2)], F(8, 9), True),
            ([(i, (i+1) % 3, (i+2) % 3) for i in levels], F(1), False),
        ]
        for rows, accuracy, pairwise in cases:
            for i in levels:
                self.assertEqual(Counter(r[i] for r in rows),
                                 {s: len(rows)//3 for s in levels})
            for i,j in combinations(levels, 2):
                counts = Counter((r[i], r[j]) for r in rows)
                self.assertEqual(all(9*counts[s] == len(rows)
                                     for s in product(levels, repeat=2)), pairwise)
            for n in range(1, 4):
                score = 1-F(sum(0 not in r[:n] for r in rows), 2*len(rows))
                self.assertLessEqual(score, F(1, 2)+F(n, 6))
                if accuracy == 1:
                    self.assertEqual(score, F(1, 2)+F(n, 6))
            self.assertEqual(score, accuracy)


class GridDesign(unittest.TestCase):
    def test_grid_risk(self):
        # Integrate over the common offset exactly on each constant-bit interval.
        for n in (1, 2, 3, 7, 16):
            worst = F(0)
            for j in range(8*n+1):
                p = F(j, 8*n)
                f = (n*p) % 1
                mean = mse = tagged_mean = tagged_mse = F(0)
                for lo, hi in ((F(0), f), (f, F(1))):
                    if lo == hi:
                        continue
                    u = (lo+hi)/2
                    count = sum((i+u)/n < p for i in range(n))
                    self.assertEqual(count, int(n*p) + int(u < f))
                    width = hi-lo
                    err = F(count, n)-p
                    mean += width*err
                    mse += width*err**2
                    # The scaled tagged error is affine with slope one in u.
                    a, b = (count+v-F(1, 2)-n*p for v in (lo, hi))
                    tagged_mean += (b*b-a*a)/(2*n)
                    tagged_mse += (b**3-a**3)/(3*n*n)
                self.assertEqual((mean, tagged_mean), (0, 0))
                self.assertEqual(mse, f*(1-f)/n**2)
                self.assertEqual(tagged_mse, F(1, 12*n*n))
                worst = max(worst, mse)
            self.assertEqual(worst, F(1, 4*n*n))

    def test_quantized_offset(self):
        for m in (1, 2, 3, 4, 8, 16):
            worst = F(0)
            for j in range(8*m+1):
                f = F(j, 8*m)
                mean = risk = F(0)
                for i in range(m):
                    lo, hi = F(i, m), F(i+1, m)
                    a = (lo+hi)/2-F(1, 2)
                    left = max(F(0), min(f, hi)-lo)
                    right = hi-lo-left
                    mean += left*(1+a-f) + right*(a-f)
                    risk += left*(1+a-f)**2 + right*(a-f)**2
                s = (m*f) % 1
                self.assertEqual(mean, 0)
                self.assertEqual(risk, F(m*m-1, 12*m*m)+s*(1-s)/(m*m))
                worst = max(worst, risk)
            self.assertEqual(worst, F(1, 12)+F(1, 6*m*m))
