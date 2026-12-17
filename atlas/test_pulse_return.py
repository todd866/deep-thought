"""Exact rational checks of reversible dynamics and hidden return channels."""
from fractions import Fraction as F
from random import Random
import unittest


def system(a,b,c):
    n = len(a)
    w = [[F(0)]*(3*n) for _ in range(3*n)]
    for block,i,j in [(a,0,n),(b,n,2*n),(c,0,2*n)]:
        for r in range(n):
            for s in range(n):
                w[i+r][j+s] = w[j+s][i+r] = block[r][s]
    assert all(sum(map(abs,row))<=1 for row in w)
    return w


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def step(w,p,x):
    return x,[dot(row,x)-v for row,v in zip(w,p)]


def energy(w,p,x):
    return dot(p,p)+dot(x,x)-dot(p,[dot(row,x) for row in w])


def run(w,x,t):
    p = [0]*len(x)
    for _ in range(t):
        p,x = step(w,p,x)
    return x


def trace3(w):
    return sum(run(w,[int(i==j) for j in range(len(w))],3)[i] for i in range(len(w)//3))


class PulseReturn(unittest.TestCase):
    def test_energy_and_trace(self):
        rng = Random(3441)
        for n in (1,2,3,5):
            a,b,c = [[[F(rng.randint(-3,3),6*n) for _ in range(n)] for _ in range(n)]
                     for _ in range(3)]
            w = system(a,b,c)
            p,x = [list(range(3*n)),list(reversed(range(3*n)))]
            e = energy(w,p,x)
            for _ in range(12):
                y,z = step(w,p,x)
                self.assertEqual(step(w,z,y),(x,p))
                self.assertEqual(energy(w,y,z),e)
                self.assertLessEqual(dot(y,y)+dot(z,z),2*e)
                p,x = y,z
            expected = sum(a[i][k]*b[k][j]*c[i][j]
                           for i in range(n) for j in range(n) for k in range(n))
            self.assertEqual(trace3(w),2*expected)

    def test_hidden_return(self):
        z = [1,-1,1,-1]
        a = [[F(x*y,8) for x in z] for y in z]
        w = system(a,a,a)
        zero = [[0]*12 for _ in range(12)]
        for v in ([1,1,0,0],[0,1,1,0],[0,0,1,1]):
            self.assertEqual(dot(z,v),0)
            for t in range(10):
                self.assertEqual(run(w,v+[0]*8,t),run(zero,v+[0]*8,t))
        self.assertEqual(trace3(zero),0)
        self.assertEqual(trace3(w),F(1,4))

    def test_elastic_match_with_hidden_link(self):
        a,b = [[F(1,4)]],[[F(1,3)]]
        first,second,third = [],[],[]
        for c in (F(-1,5),F(0),F(1,5)):
            w = system(a,b,[[c]])
            first.append(run(w,[0,0,1],1)[0])
            second.append(run(w,[0,0,1],2)[0])
            third.append(trace3(w))
        self.assertEqual(first,[F(-1,5),0,F(1,5)])
        self.assertEqual(second,[F(1,12)]*3)
        self.assertEqual(third,[F(-1,30),0,F(1,30)])

    def test_sign_alias_and_recovery(self):
        a = [[F(1,4),0],[0,F(1,5)]]
        b = [[F(1,7),F(-1,8)],[F(1,9),0]]
        c = [[F(-1,6),F(1,8)],[F(1,9),F(-1,5)]]
        w = system(a,b,c)
        alt = system(a,b,[[-v for v in row] for row in c])
        for j in range(2):
            f = [int(j==k) for k in range(2)]
            for t in range(16):
                x,y = [run(s,[0]*4+f,t) for s in (w,alt)]
                self.assertEqual([v*v for v in x],[v*v for v in y])
                self.assertEqual(y,[v*(-1)**(t+int(i//2==1)) for i,v in enumerate(x)])
            # Same unknown network, two opposite reference pulses.
            pos,neg = [run(w,[0,0,sign,sign]+f,1) for sign in (1,-1)]
            for i in range(2):
                eps = F(1,1000)
                value = (pos[i]**2-neg[i]**2)/(4*a[i][i])
                self.assertEqual(value,c[i][j])
                noisy = (pos[i]**2+eps-(neg[i]**2-eps))/(4*a[i][i])
                self.assertEqual(abs(noisy-value),eps/(2*abs(a[i][i])))

    def test_continuous_signature(self):
        # Differentiate q''=Kq recursively and convolve the derivatives for q².
        from math import comb
        a,b = [[F(1,4)]],[[F(1,3)]]
        indirect = F(1,12)
        for d in (F(0),F(1,5),F(2)):
            results = []
            for c in (F(1,5),F(-1,5)):
                w = system(a,b,[[c]])
                for i in range(3):
                    w[i][i] -= d
                jets = [[0,0,1],[0,0,0]]
                for k in range(5):
                    jets.append([dot(row,jets[k]) for row in w])
                powers = [sum(comb(k,j)*jets[j][0]*jets[k-j][0] for j in range(k+1))
                          for k in range(7)]
                self.assertEqual(powers[:6],[0,0,0,0,6*c*c,0])
                self.assertEqual((powers[6]+10*d*powers[4])/(30*indirect),c)
                self.assertEqual(run(w,jets[0],2)[0],indirect-2*d*c)
                results.append(powers[6])
            self.assertEqual(results[0]-results[1],60*F(1,5)*indirect)
