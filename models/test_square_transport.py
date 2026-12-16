"""Finite checks of the strategies, density optimizers and rigidity."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
import unittest

if __package__:
    from .square_transport import (BINARY,CHANNELS,CYCLIC,certificate,contrast,
                                   equilibrium,extreme_vectors,risk,target,transport_lift)
else:
    from square_transport import (BINARY,CHANNELS,CYCLIC,certificate,contrast,
                                  equilibrium,extreme_vectors,risk,target,transport_lift)


class TransportTests(unittest.TestCase):
    def test_perfect_for_every_phase(self):
        for p in CHANNELS:
            for row,one in enumerate(p):
                for bit,prob in enumerate((1-one,one)):
                    if prob:
                        for j in range(3):
                            a = (1,1,0) if row==0 else (0,0,0)
                            b = tuple(int(i==(target(p,bit) if j==2 else 0)) for i in range(3))
                            self.assertEqual(sum(b)%2,1)
                            self.assertEqual(a[j],b[row])

    def test_sharp_constants(self):
        for e in (F(0),F(1,10),F(1,2),F(999,1000)):
            self.assertEqual(risk(BINARY,e),e)
            self.assertEqual(risk(CYCLIC,e),e/2)
        self.assertEqual(certificate(CYCLIC),F(1,2))

    def test_rigidity_for_six_sectors(self):
        optimal = []
        for case in combinations_with_replacement(CHANNELS,6):
            if not equilibrium(case):
                continue
            value = risk(case)
            self.assertGreaterEqual(value,certificate(case)/2)
            if value==F(1,4):
                optimal.append(case)
        self.assertEqual(len(optimal),2)
        for case in optimal:
            self.assertEqual(sorted(case.count(p) for p in CHANNELS),[0,0,0,2,2,2])

    def test_inverse_lift(self):
        e = F(2,3)
        for channels in (BINARY,CYCLIC):
            n = len(channels)
            for g in extreme_vectors(n):
                f = transport_lift(g,e)
                self.assertEqual(f[-1]-f[0],1)
                self.assertLessEqual(max(abs(v-F(i,n)) for i,v in enumerate(f)),e/4)
                weights = tuple(b-a for a,b in zip(f,f[1:]))
                self.assertTrue(all(w>0 for w in weights))
                self.assertEqual(weights,tuple((1+e*t)/n for t in g))
                self.assertLessEqual(contrast(channels,weights),risk(channels,e))
