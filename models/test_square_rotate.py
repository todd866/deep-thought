from fractions import Fraction as F
from itertools import product
from math import comb
from unittest import TestCase

from models.square_rotate import certified_bias,gradient,profile
from models.square_exposure import shift_bound


class RotateTest(TestCase):
    def test_comparison(self):
        self.assertEqual(profile(2049,187,5),{5:187,8:312,9:3600})
        self.assertEqual(187*81+312*3+3600,3**9)
        self.assertGreater(certified_bias(4096,22,5,F(999999,10**6)),F(98956,100000))
        self.assertLess(shift_bound(4096,1970,10**6),F(9865,10000)**2)

    def test_gradient(self):
        for n in range(1,101):
            self.assertEqual(gradient(n),1)
        for length in range(1,8):
            for vec in product((-1,0,1),repeat=length):
                tail = sum(x*x for x in vec)-F(sum(vec)**2,length)
                grad = sum((x-y)**2 for x,y in zip(vec,vec[1:]))
                self.assertLessEqual(tail,F(length**2,8)*grad)

    def test_small_rotation(self):
        # Four exact addresses. On three qubits use two singleton and two
        # weight-three directions from a tree with leaf counts 2,2,3.
        # A spare axis can be selected at weight two.
        for lam in (F(1,2), F(9,10), F(999,1000), F(1)):
            low,high = lam,lam**3
            y = z = [F(0)]*4
            cost = loss = dotloss = 0
            norm = comb(6,3)
            for u in (1,3,3,1):
                y = [F(u)]+y[:-1]
                before = [F(u)]+z[:-1]
                # A shift drops the previous last coordinate, possibly noisy.
                loss += z[-1]**2
                z = []
                for i in (0,2):
                    avg = sum(before[i:i+2])/2
                    z.extend(low*avg+high*(v-avg) for v in before[i:i+2])
                    a,b = y[i:i+2]
                    cost += ((a+b)**2*(1-low)/(1+low)+(a-b)**2*(1-high)/(1+high))/2
                loss += sum(v*v-w*w for v,w in zip(before,z))
                dotloss += sum(a*(v-w) for a,v,w in zip(y,before,z))
            score = sum(v*w for v,w in zip(y,z))/norm
            self.assertEqual(1-score,dotloss/norm)
            self.assertEqual(loss+sum(v*v for v in z),norm)
            self.assertLessEqual(dotloss**2,cost*loss)
            self.assertGreaterEqual(score,(norm-cost)/(norm+cost))
