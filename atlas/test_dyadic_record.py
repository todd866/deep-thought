"""Indexing starts at one. All checks use integer arithmetic."""
from itertools import accumulate
from unittest import TestCase


def bit(n):
    if n <= 0:
        raise ValueError("positive index required")
    return ((n & -n).bit_length()-1)%2


def triple_error(n):
    value = 0
    sign = 1
    while n:
        value -= sign*(n%2)
        sign = -sign
        n //= 2
    return value


def finite_bit(n,k):
    if n % (1 << k):
        return bit(n)
    return (k%2) ^ int((n >> k)%3 == 0)


class DyadicRecord(TestCase):
    def test_errors(self):
        for n,c in enumerate(accumulate((bit(i) for i in range(1,65537)),initial=0)):
            self.assertEqual(3*c-n,triple_error(n))
            self.assertLessEqual(abs(triple_error(n)),n.bit_length())
        for k in range(128):
            n = (4**k-1)//3
            self.assertEqual(triple_error(n),-k)
            self.assertEqual(triple_error(2*n),k)

    def test_crossing(self):
        for i in range(12):
            for j in range(12):
                k = max(i,j).bit_length()
                for h in (0,1):
                    center = 2**(k+((k-h)%2))
                    obs = [bit(t) for t in range(center-i,center+j+1)]
                    want = [bit(t) for t in range(i,0,-1)]+[h]+[bit(t) for t in range(1,j+1)]
                    self.assertEqual(obs,want)
                    self.assertEqual(list(reversed(obs)),
                                     [bit(t) for t in range(j,0,-1)]+[h]+[bit(t) for t in range(1,i+1)])

    def test_finite_mimic(self):
        for k in range(12):
            m = 1 << k
            period = [finite_bit(t,k) for t in range(1,3*m+1)]
            self.assertEqual(sum(period),m)
            self.assertEqual(period[:m-1],[bit(t) for t in range(1,m)])
            for n,c in enumerate(accumulate(period,initial=0)):
                self.assertLessEqual(abs(3*c-n),k+2)
            # First differing tail symbol occurs at quotient 2.
            self.assertNotEqual(finite_bit(2*m,k),bit(2*m))

    def test_periodic_coupling(self):
        for k in range(8):
            m = 1 << k
            for n in range(1,20):
                possible = sum(any((j+i)%m==0 for i in range(n)) for j in range(m))
                self.assertEqual(possible,min(m,n))
