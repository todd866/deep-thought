"""Check phase identities, exact dither areas, kernel sizes and trial errors."""
from fractions import Fraction as F
from itertools import product
from math import prod
import unittest

if __package__:
    from .phase_closure import closure, match_probability, symbols, errors
    from .phase_direction import clip, area
    from .phase_sparse import phase_rows
else:
    from phase_closure import closure, match_probability, symbols, errors
    from phase_direction import clip, area
    from phase_sparse import phase_rows


def det(rows):
    a = [list(map(F, row)) for row in rows]
    for j, row in enumerate(a):
        if not row[j]:
            pivot = next(i for i in range(j+1, len(a)) if a[i][j])
            a[j], a[pivot] = a[pivot], [-x for x in row]
            row = a[j]
        for i in range(j+1, len(a)):
            r = a[i][j]/row[j]
            a[i] = [x-r*y for x, y in zip(a[i], row)]
    return prod(row[i] for i, row in enumerate(a))


def polygon_mass(delta):
    # Conditional on the first two centered bins, integrate the third.
    square = [(F(x, 2), F(y, 2)) for x, y in [(1,1), (-1,1), (-1,-1), (1,-1)]]
    total = F(0)
    for j in (-1, 0, 1):
        c = 3*(delta%1+j)
        total += area(clip(clip(square, 1, 1, c+F(1, 2)), -1, -1, F(1, 2)-c))
    return total


class ClosureTests(unittest.TestCase):
    def test_measurement(self):
        for k in range(2, 13):
            w = [F(j**2+3, 31) for j in range(k)]
            for _ in range(k+1):
                w.append((sum(w[-k:])+F(4, 29))%1)
            for i in range(k):
                y = [(w[t]+F(3, 7)+t*F(4, 11))%1 for t in (i, i+k, i+k+1)]
                self.assertEqual(closure(k, y), ((k-1)*(w[i+k]-w[i]))%1)

    def test_kernel_degree(self):
        for k in range(2, 16):
            v = phase_rows(k, 2*k)
            matrix = [[a-(k+1)*b+k*c for a,b,c in zip(v[i], v[i+k], v[i+k+1])]
                      for i in range(k)]
            self.assertEqual(abs(det(matrix)), (k-1)**(k+1))

    def test_lock_and_partial_lock(self):
        for k in range(2, 5):
            m = k-1
            n = m*m
            count = 0
            for w in product(range(n), repeat=k):
                xs = list(w)
                for _ in range(k+1):
                    xs.append(sum(xs[-k:])%n)
                zero = all((xs[i]-(k+1)*xs[i+k]+k*xs[i+k+1])%n == 0 for i in range(k))
                self.assertEqual(zero, len({x%m for x in w}) == 1)
                count += zero
            self.assertEqual(count, m**(k+1))
        # The first closure is zero for all starts (a,b,c,-b-c).
        a, b, c = F(2, 17), F(1, 7), F(2, 11)
        x = [a, b, c, (-b-c)%1]
        for _ in range(3):
            x.append(sum(x[-4:])%1)
        self.assertEqual(closure(4, (x[0], x[4], x[5])), 0)
        self.assertNotEqual(closure(4, (x[1], x[5], x[6])), 0)

    def test_areas_and_symbols(self):
        for i in range(-48, 49):
            delta = F(i, 48)
            self.assertEqual(match_probability(delta), polygon_mass(delta))
        self.assertEqual(match_probability(0), F(3, 4))
        self.assertEqual(match_probability(F(1, 6)), F(1, 2))
        for a, b in product(range(3), repeat=2):
            x = (F(a, 3), F(b, 3), F(2*b-a, 3))
            self.assertEqual(sum(symbols(4, x, 0, 0))%3, 0)
            self.assertNotEqual(sum(symbols(4, x, F(1, 7), F(1, 7)))%3, 0)

    def test_threshold(self):
        self.assertEqual(errors(16, 9), (F(238969, 4782969), F(116522275, 4294967296)))
        self.assertLess(max(errors(16, 9)), F(1, 20))
        for n in range(1, 16):
            for t in range(1, n+1):
                self.assertGreater(max(errors(n, t)), F(1, 20))
