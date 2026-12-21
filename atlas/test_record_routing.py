"""Exact closest-point checks for skew segments and planar scheduling."""
from fractions import Fraction as F
from itertools import permutations, product
import unittest


def closest(n, a, b, c, d):
    # Squared separation is ||v + t*x + u*y||^2 on the unit square.
    v = (0, a-c, 0)
    x = (n, -a, b)
    y = (-n, c, -d)
    return minimum(v,x,y)


def minimum(v,x,y):
    def dot(p, q):
        return sum(i*j for i,j in zip(p,q))
    A, B, C = dot(x,x), dot(x,y), dot(y,y)
    E, G = dot(v,x), dot(v,y)
    det = A*C-B*B
    candidates = list(product(range(2), repeat=2))
    for z in range(2):
        candidates.extend(((z, F(-G-B*z, C)), (F(-E-B*z, A), z)))
    if det:
        candidates.append((F(B*G-C*E, det), F(B*E-A*G, det)))
    return min(sum((i+t*j+u*k)**2 for i,j,k in zip(v,x,y))
               for t,u in candidates if 0 <= t <= 1 and 0 <= u <= 1)


class RecordRouting(unittest.TestCase):
    def test_static_clearance(self):
        for n in range(2,8):
            for (a,c),(b,d) in product(permutations(range(n),2), repeat=2):
                self.assertGreaterEqual(closest(n,a,b,c,d), F(1,6))

    def test_return_rail(self):
        for n in range(2,8):
            for b,d in permutations(range(n),2):
                # Last section against last section.
                self.assertGreaterEqual(minimum((0,0,b-d), (n,b,-b), (-n,-d,d)), F(1,2))
                for a in range(n):
                    # First against last, including the common join plane.
                    self.assertGreaterEqual(minimum((-n,a,-d), (n,-a,b), (-n,-d,d)), F(1,2))

    def test_near(self):
        for n in (2, 5, 100, 10**6):
            t = (1+F(1,3*n))/2
            dist = (n*(2*t-1))**2 + 2*((1-t)*(n-1)-t*(n-2))**2
            self.assertEqual(dist, F(1,6)+F(1,3*n)+F(1,2*n*n))
            self.assertLessEqual(closest(n,n-1,n-2,n-2,n-1),dist)

    def test_planar_and_lengths(self):
        for n in range(1,7):
            for p in permutations(range(n)):
                self.assertEqual(sum(n*n+a*a+b*b for a,b in enumerate(p)),
                                 n**3+2*sum(i*i for i in range(n)))
                for i in range(n):
                    for j in range(i+1,n):
                        # Relative displacement is affine. Locate any zero.
                        slope = p[i]-p[j]+j-i
                        self.assertEqual(bool(slope and 0 < F(j-i,slope) < 1),p[i]>p[j])
