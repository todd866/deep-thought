from collections import defaultdict
from fractions import Fraction as Q
from unittest import TestCase
from atlas.joint_record import parity_law, encode, decode


def marginal(law, i):
    out = defaultdict(Q)
    for x,p in law:
        out[x[:i]+x[i+1:]] += p
    return out


class Joint(TestCase):
    def test_all_marginals(self):
        for d,m in [(2,2),(3,2),(5,1)]:
            base = list(parity_law(d,m,0))
            expected = [marginal(base,i) for i in range(d)]
            for mask in range(2**(m**d)):
                law = list(parity_law(d,m,mask))
                self.assertEqual([marginal(law,i) for i in range(d)], expected)
                self.assertEqual(sum(p for x,p in law if x not in dict(base)),
                                 Q(mask.bit_count(),m**d))

    def test_budget(self):
        for d in range(1,5):
            for depth in range(5):
                law = [(tuple(Q((j*i+3*j)%17,16) for i in range(d)), j+1)
                       for j in range(20)]
                bits, bound = encode(law,d,depth)
                self.assertLessEqual(len(bits),2*(2**d-1)*(d+4)*2**(depth*d))
                self.assertLessEqual(bound,d*(Q(5,4**(depth+1))-Q(1,8**depth)))
                recovered = decode(bits,d,depth)
                self.assertEqual(sum(p for _,p in recovered),1)
                self.assertTrue(all(p>0 for _,p in recovered))

    def test_exact_vertices(self):
        for mask in (0,1,85,255):
            law = list(parity_law(3,2,mask))
            bits,_ = encode(law,3,2)
            self.assertEqual(sorted(decode(bits,3,2)),sorted(law))

    def test_invalid(self):
        for bad in ("", "11111", "000000"):
            with self.assertRaises(ValueError):
                decode(bad,1,1)
