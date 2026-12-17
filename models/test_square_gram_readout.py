from math import cos, pi, sqrt
from random import Random
import unittest
from models.square_gram_readout import gram, from_scores, payoff
from models.square_harmonics import pair


class NoisyStars(unittest.TestCase):
    def test_adversarial_stars(self):
        rng = Random(912)
        n = 17
        for spread in (0.,1e-7,1e-4,.1,pi):
            x = [rng.choice((0.,pi/2))+spread*rng.uniform(-1,1) for _ in range(n)]
            for eta in (1e-12,1e-9,1e-5,.01):
                for sign in (-1,1):
                    seen = set()
                    def truth(i,j):
                        return cos(2*(x[i]-x[j]))
                    def query(i,j):
                        self.assertTrue(0<=i<j<n)
                        self.assertNotIn((i,j),seen)
                        seen.add((i,j))
                        return truth(i,j)+sign*eta*(-1)**(i+j)
                    p,read = gram(n,query,eta)
                    self.assertEqual(len(seen),2*n-3)
                    for i in range(n):
                        for j in range(i):
                            self.assertLessEqual(abs(read(i,j)-truth(i,j)),12*eta+1e-14)

    def test_two_compatible_worlds(self):
        ratios = []
        for t in (.01,.001,.0001):
            x = (0.,2*t,pi/2+t,pi/2+t)
            y = (0.,2*t,pi/2+t,pi/2-t)
            def scores(i,j):
                return pair(x[i]-x[j]),pair(y[i]-y[j])
            eps = abs(pair(pi/2-t)-pair(pi/2-3*t))/2
            def query(i,j):
                self.assertNotEqual((i,j),(2,3))
                a,b = scores(i,j)
                self.assertLessEqual(abs(a-b)/2,eps+1e-15)
                return (a+b)/2
            p,read = from_scores(4,query,eps)
            self.assertEqual(p,1)
            a,b = scores(2,3)
            self.assertGreater(abs(a-b),.4*sqrt(eps))
            ratios.append(abs(a-b)/eps)
            for z in (x,y):
                g = cos(2*(z[2]-z[3]))
                self.assertLessEqual(abs(read(2,3)-g),12*64*sqrt(2)*eps)
                self.assertLessEqual(abs(payoff(read(2,3))-pair(z[2]-z[3])),
                                     sqrt(6*64*sqrt(2)*eps)/16)
        self.assertGreater(ratios[-1],90*ratios[0])
