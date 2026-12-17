from fractions import Fraction as F
from math import comb, erf, pi, sqrt
from unittest import TestCase

from models.square_spectrum import certify,design,estimate,residuals


class SpectrumTest(TestCase):
    def test_energy(self):
        for a,c in [(F(-3,5),F(5,13)), (F(1,2),F(2,3))]:
            inputs = [2,-3,6,7,0,-4,5]
            outputs = list(residuals(inputs,[(a,c)]))
            s=y=0
            for u,z in zip(inputs,outputs):
                before = u*u+s*s/(1-a*a)+y*y/((1-a*a)*(1-c*c))
                t = (1-a*a)*u+a*s
                s,y = y-c*t,c*y+(1-c*c)*t
                self.assertEqual(before,z*z+s*s/(1-a*a)+y*y/((1-a*a)*(1-c*c)))

    def test_transfer(self):
        radius,cosine = F(3,4),F(2,3)
        params = [(-radius**2,2*radius*cosine/(1+radius**2))]
        inputs = [1,2,-2,3]+[0]*10
        out = list(residuals(inputs,params))
        for i in range(2,len(inputs)):
            b = 2*radius*cosine
            self.assertEqual(out[i]-b*out[i-1]+radius**2*out[i-2],
                             radius**2*inputs[i]-b*inputs[i-1]+inputs[i-2])

    def test_rounding(self):
        for n in (16,32,64):
            pairs = [(F(-3,4),F(7,8)),(F(-5,8),F(1,4))]
            out = list(residuals((comb(n,j) for j in range(n+1)),pairs))
            exact = 1-sum(x*x for x in out[:-1])/comb(2*n,n)
            self.assertLessEqual(certify(n,pairs,8),exact)

    def test_finite_cases(self):
        for n,m,w,s,target in [(256,16,5.2,.4,999320),(1024,32,5.6,.28,999696),
                               (4096,64,5.8,.16,999862)]:
            bound = certify(n,design(n,m,w,s))
            self.assertGreaterEqual(bound,F(target,10**6)**2)
            self.assertLess(abs(estimate(n,design(n,m,w,s))-sqrt(bound)),.00001)

    def test_real_limit(self):
        # A double real pole has cos(theta)=1.
        r = F(31,32)
        params = [(float(-r*r),float(2*r/(1+r*r)))]*32
        self.assertLess(abs(estimate(4096,params)**2-erf(1)),.003)
        self.assertGreater(erf(pi),.99998)

    def test_two_qubit_gate_words(self):
        from itertools import product
        from models.square_quantum import gates, mul, adj, scale, combine
        eye,axes,_,_ = gates(2)
        x,y,port,_ = axes
        omega = eye
        for axis in axes:
            omega = mul(omega,axis)
        first = mul(omega,combine(scale(x,2),port,-1))
        second = mul(omega,combine(scale(y,2),x,-3))
        plus = mul(second,first)
        minus = mul(plus,mul(omega,port))
        for gate in (plus,minus):
            self.assertEqual(mul(gate,adj(gate)),scale(eye,65))
        for n in range(4):
            total = scale(eye,0)
            for word in product((-1,0,1),repeat=n):
                z = mul(mul(plus,port),adj(plus))
                for sign in word:
                    if sign:
                        u = plus if sign==1 else minus
                        z = mul(mul(u,z),adj(u))
                    else:
                        z = scale(z,130)
                total = combine(total,z)
            energy = int(mul(total,total)[0][0].real)
            w = [F(comb(n,k),2**n) for k in range(n+1)]
            out = list(residuals(w,[(F(-3,5),F(5,13))]))
            self.assertEqual(F(energy,(65*260**n)**2),
                             sum(t*t for t in w)-sum(t*t for t in out[:-1]))
