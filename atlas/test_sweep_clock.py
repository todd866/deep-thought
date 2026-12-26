"""Check both directions of the driver and the actual six writer ticks per lap."""
import unittest
from itertools import product


def forward(s,a,b):
    if b:
        return s,a+1,b-1
    if s:
        return True,0,a+1
    return (False,0,a-1) if a else (True,0,0)


def back(s,a,b):
    if a:
        return s,a-1,b+1
    if not s:
        return False,b+1,0
    return (True,b-1,0) if b else (False,0,0)


class SweepClock(unittest.TestCase):
    def test_bijection(self):
        for z in product((False,True),range(40),range(40)):
            self.assertEqual(back(*forward(*z)),z)
            self.assertEqual(forward(*back(*z)),z)

    def test_trajectory(self):
        marks = {k*(k+1)//2 for k in range(200)}
        for labels in (2,5,12):
            z,ring,bit = (True,0,0),0,0
            for t in range(10000):
                offset = int(z[1] != 0)
                self.assertEqual(offset==0,t in marks)
                old = bit
                for j in range(6):
                    self.assertEqual(ring//3,t%labels)
                    if offset <= j < offset+3:
                        bit ^= int(ring%3 == 0)
                    else:
                        ring = (ring+1)%(3*labels)
                self.assertEqual(bit,old^(t in marks))
                z = forward(*z)

    def test_minimum_replay(self):
        z = True,0,0
        prefix = []
        for n in range(1,257):
            prefix.append(int(z[1] != 0))
            z = forward(*z)
            period = next(d for d in range(1,n+1) if prefix[d:]==prefix[:-d])
            self.assertEqual(period,n-int(n>1 and prefix[-1]==0))


if __name__ == '__main__':
    unittest.main()
