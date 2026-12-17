"""Equal-energy sign controls for the two layers of four active balls."""
from fractions import Fraction as F
from itertools import product
from math import comb
import unittest


class QuarterAudit(unittest.TestCase):
    def test_axis_energies(self):
        # Sphere average of the 2k-th power of the vertical cosine.
        def avg(k):
            return F(1, 2*k+1)
        horizontal = avg(2)-avg(3)
        vertical = avg(1)-2*avg(2)+avg(3)
        self.assertEqual((horizontal, vertical), (F(6,105), F(8,105)))
        self.assertEqual(vertical/(horizontal+vertical), F(4,7))

    def test_sign_ensemble(self):
        counts = {}
        alternating = 0
        radii = [F(1)]*4+[F(1,2)]*4
        for signs in product((-1,1), repeat=8):
            # Integral factors for velocity, first and second derivatives squared.
            for k, expected in [(3,F(9,2)), (1,6), (-1,12)]:
                self.assertEqual(sum(s*s*r**k for s,r in zip(signs,radii)), expected)
            p = sum(signs)
            counts[p] = counts.get(p,0)+1
            if all(signs[j] == -signs[4*(j//4)+(j+1)%4] for j in range(8)):
                alternating += 1
                self.assertEqual(p, 0)
        self.assertEqual(counts, {2*j-8: comb(8,j) for j in range(9)})
        self.assertEqual((counts[0], alternating), (70,4))

    def test_balanced_power_curvature(self):
        groups = {}
        for signs in product((-1, 1), repeat=8):
            if sum(signs):
                continue
            small = sum(signs[4:])
            weighted = sum(signs[:4]) + 4*small
            assert weighted == 3*small
            alternating = all(signs[j] == -signs[j+1] for j in (0,1,2,4,5,6))
            n, a = groups.get(small, (0, 0))
            groups[small] = n+1, a+int(alternating)
        self.assertEqual(groups, {-4:(1,0), -2:(16,0), 0:(36,4), 2:(16,0), 4:(1,0)})

    def test_rotation_averaged_response(self):
        # Representatives AA+, AA-, AD0..1, DA0..1, DD0..3. A alternates, D has adjacent +.
        a, d = (1,-1,1,-1), (1,1,-1,-1)
        def rot(x, k):
            return x[k:]+x[:k]
        def orbit(x):
            return {rot(x[:4], k)+rot(x[4:], k) for k in range(4)}
        reps = [a+a, a+rot(a,1), a+d, a+rot(d,1), d+a, rot(d,1)+a]+[d+rot(d,k) for k in range(4)]
        orbits = [orbit(x) for x in reps]
        balanced = {x for x in product((-1,1), repeat=8) if sum(x[:4]) == sum(x[4:]) == 0}
        self.assertEqual([len(o) for o in orbits], [2,2]+[4]*8)
        self.assertEqual(set.union(*orbits), balanced)
        # Average every basis monomial, so the checks apply to all polynomial
        # responses through degree two, including unrestricted cross-ring terms.
        for i in range(8):
            for o in orbits:
                self.assertEqual(sum(x[i] for x in o), 0)
            for j in range(i,8):
                p,q,r,r1,s,s1,t,u,v,w = [F(sum(x[i]*x[j] for x in o), len(o)) for o in orbits]
                self.assertEqual((r,s), (r1,s1))
                self.assertEqual(t+v, u+w)
                self.assertEqual((p+q+t+v)/2, r+s)
