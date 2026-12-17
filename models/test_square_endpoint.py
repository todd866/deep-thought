from math import pi
from random import Random
import unittest
from models.square_endpoint import predict
from models.square_harmonics import pair


class Endpoint(unittest.TestCase):
    def check_world(self,x,eps,noise):
        seen = set()
        n = len(x)
        def query(i,j):
            self.assertTrue(0<=i<j<n)
            self.assertNotIn((i,j),seen)
            seen.add((i,j))
            return pair(x[i]-x[j])+eps*noise(i,j)
        estimate = predict(n,query,eps)
        self.assertLessEqual(len(seen),4*n-3)
        count = len(seen)
        for i in range(n):
            for j in range(i+1):
                self.assertLessEqual(abs(estimate(i,j)-pair(x[i]-x[j])),140*eps+1e-14)
        self.assertEqual(count,len(seen))
        return seen

    def test_shapes(self):
        rng = Random(721)
        for n in (3,4,11,57):
            for scale in (0.,1e-6,.04,.158,.16,pi):
                x = [rng.uniform(-scale,scale)+rng.choice((0.,pi/2)) for _ in range(n)]
                for eps in (1e-11,1e-6,.00062,.000625):
                    self.check_world(x,eps,lambda i,j:rng.choice((-1,1)))
                    self.check_world(x,eps,lambda i,j:(-1)**i)

    def test_previous_blind_pair(self):
        for t in (.01,.001,.0001):
            eps = abs(pair(pi/2-t)-pair(pi/2-3*t))/2
            for sign in (-1,1):
                x = (0.,2*t,pi/2+t,pi/2+sign*t)
                seen = self.check_world(x,eps,lambda i,j:-sign if (i,j)==(1,3) else 0.)
                self.assertIn((2,3),seen)
