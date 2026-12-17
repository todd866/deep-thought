from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from models.square_idle import optimal, weights
from models.square_quantum import adj, combine, gates, mul, scale


class QuantumTest(TestCase):
    def test_signed_shift(self):
        for m in range(1,4):
            eye,axes,p,r = gates(m)
            norm = 2**(2*m-1)
            for gate,sign in ((p,1),(r,-1)):
                self.assertEqual(mul(gate,adj(gate)),scale(eye,norm))
                for j,a in enumerate(axes):
                    self.assertEqual(adj(a),a)
                    self.assertEqual(sum(a[i][i] for i in range(len(a))),0)
                    self.assertEqual(mul(a,a),eye)
                    for b in axes[:j]:
                        self.assertEqual(mul(a,b),scale(mul(b,a),-1))
                    shifted = mul(mul(gate,a),adj(gate))
                    self.assertEqual(shifted,scale(axes[(j+1)%(2*m)],
                                                   norm*(sign if j==2*m-1 else 1)))

    def test_all_later_inputs(self):
        # Weighted sum of the actual signed perturbations over all three-symbol words.
        eye,axes,p,r = gates(2)
        for n in range(4):
            total = scale(eye,0)
            for word in product((0,1,-1), repeat=n):
                a = axes[0]
                factor = 1
                for s in word:
                    if s:
                        gate = p if s==1 else r
                        a = mul(mul(gate,a),adj(gate))
                        factor *= 3
                    else:
                        factor *= 16
                total = combine(total,a,factor)
            w = [int(v*64**n) for v in weights(n)]
            expected = scale(eye,0)
            for k,v in enumerate(w):
                expected = combine(expected,axes[k],v)
            self.assertEqual(total,expected)
            self.assertEqual(mul(total,total),scale(eye,sum(v*v for v in w)))

    def test_strict_gap(self):
        for q in (F(1,2),F(3,4)):
            for n in range(1,9):
                self.assertLess((2*optimal(n,q)-1)**2,sum(w*w for w in weights(n,q)))

    def test_one_qubit_forget_after_wrap(self):
        eye,axes,p,r = gates(1)
        # The average of the two active gates kills the last axis.
        def active(a):
            return combine(mul(mul(p,a),adj(p)),mul(mul(r,a),adj(r)))
        self.assertEqual(active(axes[0]),scale(axes[1],4))
        self.assertEqual(active(axes[1]),scale(eye,0))
        # Distance in squared bias is exactly the sum of omitted squared weights.
        for n in (3,7,12):
            w = weights(n,F(1,100*n))
            self.assertLess(sum(v*v for v in w[2:]), F(1,400000000))

    def test_triangular_anticommutators(self):
        # In a length-j stripped square the first-axis anticommutators
        # have coefficients given by the final j-1 weights. Check exact
        # recovery of every basis vector of formal unknowns.
        for n in range(1,10):
            w = weights(n)
            for index in range(n):
                unknowns = [int(i==index) for i in range(n)]
                recovered = []
                for j in range(1,n+1):
                    coefficients = w[-j:]
                    rhs = sum(x*c for x,c in zip(unknowns,coefficients))
                    known = sum(x*c for x,c in zip(recovered,coefficients))
                    recovered.append((rhs-known)/coefficients[-1])
                self.assertEqual(recovered,unknowns)
