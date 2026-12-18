import unittest
from fractions import Fraction as F
from atlas.rare_readout import schedule, certificate, width


class Rare(unittest.TestCase):
    def test_targets(self):
        for m in (1, 4, 32, 128, 4096):
            for i in range(1,17):
                for j in range(1,17):
                    d, b = F(i,64), F(j,64)
                    rows = schedule(m,d,b)
                    self.assertEqual(sum(p for p,_,_ in rows), 1)
                    x,y = certificate(m,rows)
                    self.assertGreaterEqual(x,1-d)
                    self.assertGreaterEqual(y,b)
                    self.assertEqual(rows[0][1] == 0,m*(d-b) >= 1)

    def test_equal_total(self):
        for m in (16,64,256,1024):
            for d in (F(1,4), F(1,m), F(1,m*m)):
                rows = schedule(m,d,d)
                self.assertLessEqual(width(rows), 100*max(m,(m/d)**.5))

    def test_conditioned_first_angle(self):
        # Integrate cos(rounding error) over each arc cut by nearest-bin cells.
        from math import pi, sin
        from atlas.stream_reader import retention
        for m in (1, 11, 64):
            for d,b in [(F(1,6), F(1,15)), (F(1,31), F(1,5)), (F(1,9), F(1,9))]:
                rows = schedule(m,d,b)
                lo = score = 0.
                for p,w,_ in rows:
                    hi = lo + 2*pi*float(p)
                    if w:
                        for j in range(w+1):
                            center = 2*pi*j/w
                            a = max(lo-center,-pi/w)
                            z = min(hi-center,pi/w)
                            if a < z:
                                score += (sin(z)-sin(a))*retention(w)**(m-1)/(2*pi)
                    lo = hi
                self.assertGreaterEqual(score, certificate(m,rows)[0])

    def test_reject(self):
        for args in [(0,.1,.1),(1,0,.1),(2,.1,.3)]:
            with self.assertRaises(ValueError):
                schedule(*args)
