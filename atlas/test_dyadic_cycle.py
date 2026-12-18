from unittest import TestCase
from atlas.dyadic_cycle import count, first_conflict, minimum_period, read
from atlas.test_dyadic_record import bit


class Cycle(TestCase):
    def test_first_conflict(self):
        for p in range(1,1025):
            self.assertEqual(first_conflict(p),
                next(i for i in range(p+1,3*p+1) if bit(i)!=bit(i-p)))

    def test_minimum(self):
        for n in range(301):
            bits = [bit(i) for i in range(1,n+1)]
            def feasible(p):
                ones = sum(bits[:p])
                return (ones <= p//3 and min(n,p)-ones <= 2*p//3
                        and all(bits[i]==bits[i-p] for i in range(p,n)))
            p = minimum_period(n)
            self.assertEqual(p,next(j for j in range(3,3*n+4,3) if feasible(j)))
            self.assertEqual(bits,[read(n,p,j+1) for j in range(n)])
            self.assertEqual(sum(read(n,p,j+1) for j in range(p)),p//3)

    def test_sharp(self):
        for k in range(64):
            q = 2**k
            self.assertEqual(minimum_period(5*q-1),3*q)
            self.assertEqual(first_conflict(3*q),5*q)
            self.assertEqual(count(3*q),q)

    def test_jump(self):
        for k in range(96):
            n = 5 << k
            self.assertEqual(minimum_period(n),n+1+k%2)
            self.assertEqual(3*count(n)-n,2 if k%2 else -2)
