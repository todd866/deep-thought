from itertools import product
from unittest import TestCase


def decode(m,s,h,eps):
    return [m[h] if i==h else s[i]-m[h]-eps for i in range(len(m))]


def err(x,y):
    return min(max(abs(a-sign*b) for a,b in zip(x,y)) for sign in (-1,1))


class TestAdaptiveMix(TestCase):
    def test_ties_and_signs(self):
        for x in product(range(-4,5),repeat=3):
            for noises in product((-1,1),repeat=3):
                m = [abs(a)+e for a,e in zip(x,noises)]
                for h in range(3):
                    if m[h] != max(m):
                        continue
                    for es in product((-1,1),repeat=2):
                        it = iter(es)
                        s = [None if i==h else abs(x[h]+a)+next(it)
                             for i,a in enumerate(x)]
                        self.assertLessEqual(err(x,decode(m,s,h,1)),3)

    def test_shared_record(self):
        m,s = (3,3,3),(None,3,5)
        x,y = (2,2,4),(2,-4,4)
        self.assertEqual(err(x,y),6)
        for v in (x,y):
            self.assertTrue(all(abs(abs(a)-b)<=1 for a,b in zip(v,m)))
            self.assertTrue(all(abs(abs(v[0]+v[i])-s[i])<=1 for i in (1,2)))
            self.assertEqual(err(v,decode(m,s,0,1)),3)
