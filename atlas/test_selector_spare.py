from collections import Counter
from fractions import Fraction
import unittest
from atlas.test_selector_history import words, visible
from atlas.test_selector_ring import mass


def model(t, p, swap=False):
    z = (0,)*t
    pulse = (1,)+(0,)*(t-1)
    P = {x: mass(x,p) for x in words(t)}
    P[None] = P[pulse]
    P[z] -= P[None]
    F = {x: x[1:]+x[:1] for x in words(t)}
    F[None], F[pulse] = F[pulse], None
    if swap:
        F[None], F[z] = F[z], F[None]
    return F,P


def traces(F,P,n):
    out = Counter()
    for x,u in P.items():
        row = []
        for _ in range(n):
            row.append(0 if x is None else x[0])
            x = F[x]
        out[tuple(row)] += u
    return out


class TestSpare(unittest.TestCase):
    def test_spare(self):
        for t in range(1,9):
            for p in (Fraction(1,3),Fraction(1,7),Fraction(49,100)):
                F,P = model(t,p)
                self.assertEqual(len(F),2**t+1)
                self.assertEqual({F[x]:v for x,v in P.items()},P)
                self.assertGreater(min(P.values()),0)
                self.assertEqual(traces(F,P,t), {x:mass(x,p) for x in words(t)})
                law = traces(F,P,t+1)
                self.assertEqual(sum(v for x,v in law.items() if x[0]!=x[-1]),
                                 2*p*(1-p)**(t-1))

    def test_delayed_distinction(self):
        for t in range(1,7):
            a,b = [model(t,Fraction(1,3),s) for s in (False,True)]
            for (F,P),length in zip((a,b),(t+1,t+2)):
                self.assertEqual({F[x]:v for x,v in P.items()},P)
                x,orbit = None,set()
                while x not in orbit:
                    orbit.add(x)
                    x = F[x]
                self.assertEqual(len(orbit),length)
            for n in (t+1,t+2):
                v,w = [visible(traces(*m,n),n) for m in (a,b)]
                self.assertEqual(v==w, n==t+1)
