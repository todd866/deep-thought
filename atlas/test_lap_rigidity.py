"""Compare a stationary and a moving internal clock with the same display."""
import unittest
from itertools import permutations
from atlas.test_overlap_clock import layer


def behaves(v,w):
    n = len(v)
    u = tuple(range(1,n))+(0,)
    for i in range(0,n,w):
        states = layer(u,v,w,2*w,{i})
        if states[-1] != {(i+w)%n}:
            return False
        if set.union(*states[:-1]) != set(range(i,i+w)):
            return False
    return True


def allowed(v,w):
    for x in range(len(v)):
        if v[x]//w != x//w:
            return False
        y = x
        for _ in range(w):
            y = v[y]
        if y != x:
            return False
    return True


class LapRigidity(unittest.TestCase):
    def test_every_pulse_permutation(self):
        for w,expected in ((1,1),(2,4),(3,9),(4,256)):
            total = 0
            for v in permutations(range(2*w)):
                actual = behaves(v,w)
                self.assertEqual(actual,allowed(v,w))
                total += actual
            self.assertEqual(total,expected)

    def test_retained_register(self):
        for labels,w,p,m in ((12,4,8,2),(3,3,11,5),(2,1,4,3)):
            d = p-w
            n = labels*d*m
            quiet = tuple((x+m)%n for x in range(n))
            pulse = tuple(range(n))
            covered = set()
            for b in range(m):
                x = b
                for lap in range(labels):
                    states = layer(quiet,pulse,w,p,{x})
                    visited = set.union(*states[:-1])
                    self.assertEqual({(y//(m*d),y%m) for y in visited},{(lap,b)})
                    self.assertTrue(covered.isdisjoint(visited))
                    covered.update(visited)
                    x = (x+d*m)%n
                    self.assertEqual(states[-1],{x})
                self.assertEqual(x,b)
            self.assertEqual(len(covered),n)

    def test_every_hidden_position(self):
        for w in range(2,33):
            moving = tuple(i*w+(a+1)%w for i in range(3) for a in range(w))
            self.assertTrue(behaves(moving,w))
            self.assertTrue(behaves(tuple(range(3*w)),w))
            for x in range(3*w):
                y = x
                trace = set()
                for _ in range(w):
                    trace.add(y)
                    y = moving[y]
                self.assertEqual(len(trace),w)
                self.assertEqual(y,x)
                self.assertEqual({s//w for s in trace},{x//w})


if __name__ == '__main__':
    unittest.main()
