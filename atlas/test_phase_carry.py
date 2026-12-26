"""Integer-only checks of the phase lift and apparent periodicity."""
from math import isqrt, gcd
import unittest


def bit(t):
    # floor(t*(sqrt(2)-1)) modulo two, evaluated without rounding.
    return (isqrt(2*t*t)-t)%2


class PhaseCarry(unittest.TestCase):
    def test_long_runs(self):
        for d,m in [(5,7),(29,41),(169,239),(985,1393)]:
            self.assertEqual(2*d*d-m*m,1)
            self.assertEqual((m-d)%2,0)
            self.assertTrue(all(bit(i*d)==0 for i in range(2*m+1)))
            self.assertEqual(bit((2*m+1)*d),1)
            self.assertEqual(bit(3),1)

    def test_writer_and_inverse(self):
        for den in range(2,22):
            for num in range(1,den):
                if gcd(num,den)!=1:
                    continue
                phase,register,ring = 0,0,0
                for t in range(4*den):
                    old = phase,register,ring
                    carry,phase = divmod(phase+num,den)
                    start = 1-carry
                    for j in range(6):
                        self.assertEqual(ring//3,t%5)
                        if start<=j<start+3:
                            register ^= int(ring%3==0)
                        else:
                            ring = (ring+1)%15
                    self.assertEqual(phase+den*register,(t+1)*num%(2*den))
                    self.assertEqual(((phase-num)%den,register^int(phase<num),(ring-3)%15),old)

    def test_sample_bound(self):
        for den in range(2,22):
            for num in range(1,den):
                for d in range(1,15):
                    rem = (num*d)%(2*den)
                    drift = min(rem,2*den-rem)
                    if drift == 0:
                        continue
                    longest = (den+drift-1)//drift
                    for x in range(den):
                        self.assertTrue(any((x+i*num*d)%(2*den)>=den for i in range(1,longest+1)))


if __name__ == '__main__':
    unittest.main()
