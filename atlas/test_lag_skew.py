from itertools import combinations_with_replacement, product
from unittest import TestCase


def score(t, xs):
    return sum(max(0, x-t) for x in xs)


class TestSkew(TestCase):
    def test_boundary_and_return(self):
        for a, error, motion in product(range(4), repeat=3):
            w = 4*error+2*motion
            if not w:
                continue
            b = a+w
            y, z = 2*w-error, motion+error
            for m, r, s in [(a,b+2*error+2*motion,b+2*error+motion),
                            (b,b,b+motion)]:
                p, q = (0,m,r), (0,m,s)
                self.assertTrue(r >= m and s >= m)
                self.assertEqual(abs(r-s),motion)
                self.assertEqual(abs(score(a,p)-y),error)
                self.assertEqual(abs(score(b,q)-z),error)
                self.assertEqual(abs(2*score(a,p)-2*score(a,q)),2*motion)

    def test_affine(self):
        for m, top, expected in [(2,(6,5,4),(4,1,2)),(4,(4,5,6),(4,1,6))]:
            obs = tuple(score(t,(0,m,r)) for t,r in zip((2,4,2),top))
            self.assertEqual(obs,expected)
            self.assertEqual(obs[0]+obs[2],2*score(2,(0,m,5)))
            self.assertEqual(obs[0]+obs[2]-2*obs[1] >= 6,m==4)

    def test_three_readings(self):
        for xs in combinations_with_replacement(range(9),3):
            for before,after in product(range(11),repeat=2):
                curvature = abs(before+after-2*score(1,xs))
                if 4+curvature >= 7:
                    continue
                for l,m,r in product((-1,1),repeat=3):
                    high = before+l+after+r-2*(score(8,xs)+m) >= 21
                    self.assertTrue(xs[1]>1 if high else xs[1]<8)
