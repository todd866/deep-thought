from fractions import Fraction as F
from itertools import product
from math import comb
from unittest import TestCase

from models.square_idle import weights
from models.square_delay import bias_squared, cascade, certified_fraction
from models.square_quantum import gates, mul, adj, scale, combine


class DelayTest(TestCase):
    def test_integer_certificate(self):
        for n,m,p,d in [(16,3,3,5),(32,5,3,4),(80,9,7,8)]:
            w = weights(n,F(1,2))
            relative = bias_squared(w,F(p,d),m)/sum(x*x for x in w)
            self.assertLessEqual(certified_fraction(n,m,p,d), relative)
            self.assertEqual(sum(comb(n,k)**2 for k in range(n+1)),comb(2*n,n))
        self.assertGreater(certified_fraction(4096,128,15,16), F(997576,10**6)**2)

    def test_allpass(self):
        for n,q,m in product((2,7,15),(F(1,3),F(3,4)),(1,2,5)):
            w = weights(n,q)
            a = F(3,5)
            cells,out = cascade(reversed(w),a,m)
            self.assertEqual(sum(x*x for x in cells)/(1-a*a)+sum(x*x for x in out),
                             sum(x*x for x in w))
            # Verify the truncated generating function identity coefficient by coefficient.
            for j in range(n+1):
                lhs = sum(comb(m,k)*(-a)**k*out[j-k] for k in range(min(j,m)+1))
                rhs = sum(comb(m,k)*(-a)**(m-k)*w[n-j+k] for k in range(min(j,m)+1))
                self.assertEqual(lhs,rhs)

    def test_one_qubit_full_words(self):
        # Conjugation by 2X+Y, divided by sqrt(5), acts as the 3/5,4/5 section.
        # X conjugation on the input flips Y, leaving the stored X axis fixed.
        eye,(x,y),_,_ = gates(1)
        plus = combine(scale(x,2),y)
        minus = mul(plus,x)
        for gate in (plus,minus):
            self.assertEqual(mul(gate,adj(gate)),scale(eye,5))
        for n in range(5):
            total = scale(eye,0)
            for word in product((-1,0,1),repeat=n):
                z = mul(mul(plus,y),adj(plus))
                for c in word:
                    if c:
                        u = plus if c==1 else minus
                        z = mul(mul(u,z),adj(u))
                    else:
                        z = scale(z,10)
                total = combine(total,z)
            norm2 = int(mul(total,total)[0][0].real)
            self.assertEqual(F(norm2,(5*20**n)**2),
                             bias_squared(weights(n,F(1,2)),F(3,5),1))
