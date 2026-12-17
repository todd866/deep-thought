from fractions import Fraction as Q
from itertools import product
from unittest import TestCase
from atlas.smooth_joint import encode, decode, repair


class ThinJoint(TestCase):
    def test_repair(self):
        for raw in product(range(-2,4), repeat=3):
            if sum(raw) < 0:
                continue
            fixed = repair(raw)
            self.assertGreaterEqual(min(fixed), 0)
            self.assertEqual(sum(fixed), sum(raw))
            for target in product(range(3), repeat=3):
                loss = lambda a: sum(abs(x-y) for x,y in zip(a,target))
                self.assertLessEqual(loss(fixed),loss(raw))

    def test_zero_region(self):
        # Exact cell averages for 8 max(x_1 - 1/2, 0), independently of x_2.
        for depth in range(1,6):
            n = 2**depth
            law = []
            for path in product(range(4), repeat=depth):
                i = sum((v%2)*2**(depth-j-1) for j,v in enumerate(path))
                law.append(max(Q(0),8*(Q(2*i+1,2*n)-Q(1,2))))
            self.assertEqual(min(law),0)
            self.assertEqual(decode(encode(law,2,depth,lip=8),2,depth,lip=8),law)

    def test_level_error(self):
        for depth in range(1,6):
            n = 2**depth
            law = []
            for path in product(range(4),repeat=depth):
                i = sum((v%2)*2**(depth-j-1) for j,v in enumerate(path))
                law.append(Q((i+1)**3-i**3,n*n))  # average of 3x²
            decoded = decode(encode(law,2,depth,lip=6),2,depth,lip=6)
            self.assertGreaterEqual(min(decoded),0)
            self.assertEqual(sum(decoded),len(law))
            for j in range(depth,0,-1):
                error = sum(abs(x-y) for x,y in zip(law,decoded))/len(law)
                self.assertLessEqual(error,sum(Q(1,2**l*16**(depth-l)) for l in range(j)))
                law,decoded = ([sum(x[i:i+4])/4 for i in range(0,len(x),4)]
                               for x in (law,decoded))
