from fractions import Fraction as Q
from itertools import product
from unittest import TestCase
from atlas.smooth_joint import encode, decode


def affine(d, depth):
    # f = 1 + mean_i (x_i-1/2) / 3. Recursively ordered cell centres.
    for path in product(range(2**d), repeat=depth):
        x = sum(Q(child.bit_count(), 2**(j+1)) for j, child in enumerate(path))
        yield 1 + (x/d + Q(1,2**(depth+1)) - Q(1,2))/3


class SmoothJoint(TestCase):
    def test_multiscale(self):
        for d in range(1,5):
            b = 2**d
            for depth in range(4):
                x = list(affine(d,depth))
                bits = encode(x,d,depth)
                y = decode(bits,d,depth)
                self.assertEqual(sum(y),len(y))
                self.assertLessEqual(len(bits),2*(b-1)*(2*d+9)*b**depth)
                for r in range(1,depth+1):
                    errors = []
                    for i in range(0,len(x),b):
                        z = [v-u for u,v in zip(x[i:i+b],y[i:i+b])]
                        avg = sum(z)/b
                        errors.extend(abs(e-avg) for e in z)
                    self.assertLessEqual(max(errors),Q(1,2**(depth-r)*16*8**r))
                    x,y = ([sum(a[i:i+b])/b for i in range(0,len(a),b)] for a in (x,y))

    def test_invalid(self):
        for bad in ([0,2],[1,1,1],[1,Q(2,3)]):
            with self.assertRaises(ValueError):
                encode(bad,1,1)
        for bad in ('','1'*10,'00000000000','?'):
            with self.assertRaises(ValueError):
                decode(bad,1,1)

    def test_uniform_marginals_opposite_interactions(self):
        from math import prod
        d, depth = 3, 3
        field = {}
        for path in product(range(2**d), repeat=depth):
            coords = tuple(sum(((c >> i)&1)*2**(depth-j-1) for j,c in enumerate(path))
                           for i in range(d))
            field[coords] = prod(Q(2*x+1, 2**(depth+1))-Q(1,2) for x in coords)/d
        for i in range(d):
            totals = {}
            for x,v in field.items():
                key = x[:i]+x[i+1:]
                totals[key] = totals.get(key,0)+v
            self.assertEqual(set(totals.values()),{0})
        records = [encode([1+s*v for v in field.values()],d,depth) for s in (-1,1)]
        self.assertNotEqual(records[0], records[1])
        for s,record in zip((-1,1),records):
            self.assertGreater(sum(s*v*(x-1) for v,x in zip(field.values(),
                                                           decode(record,d,depth))),0)
