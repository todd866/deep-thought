"""Exact finite-horizon phase intervals in turns, including both endpoints."""
from fractions import Fraction as F
from unittest import TestCase


def possible(k, drift, error):
    r = k*drift+2*error
    return F(k%2,2)-r,F(k%2,2)+r


class BeatClock(TestCase):
    def test_budget(self):
        for n in range(1,11):
            for d in (F(i,80) for i in range(11)):
                for e in (F(i,64) for i in range(10)):
                    even = max(possible(k,d,e)[1] for k in range(0,n+1,2))
                    odd = min(possible(k,d,e)[0] for k in range(1,n+1,2))
                    self.assertEqual(even < odd,(2*n-1)*d+4*e < F(1,2))

    def test_exact_contact(self):
        for n in range(1,20):
            for e in (F(0),F(1,16),F(1,8)):
                d = (F(1,2)-4*e)/(2*n-1)
                a,b = sorted((n-1,n),key=lambda k:k%2)
                self.assertEqual(possible(a,d,e)[1],possible(b,d,e)[0])

    def test_shared_offset(self):
        for k in range(100):
            for x in (F(3,7),F(-17,11),F(k**2,13)):
                self.assertEqual(((x+F(k,2))%1 - x%1)%1,F(k%2,2))
