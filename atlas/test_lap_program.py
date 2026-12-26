"""Enumerate transformations from actual pulse words, without an offset input to the writer."""
import unittest
from math import factorial
from itertools import product


def gates(m):
    return (lambda x: (-x)%m, lambda x: (1-x)%m,
            lambda x: 1-x if x < 2 else x)


def tick(s,high,labels,g):
    phase,x = s
    if high:
        return phase,g[phase%len(g)](x)
    return (phase+1)%(len(g)*labels),x


def lap(s,a,labels,g):
    w = len(g)
    label = s[0]//w
    for t in range(2*w):
        if s[0]//w != label:
            raise AssertionError((s,a,t))
        s = tick(s,a <= t < a+w,labels,g)
    if s[0] != w*((label+1)%labels):
        raise AssertionError(s)
    return s


class LapProgram(unittest.TestCase):
    def test_permutations(self):
        for m in range(2,9):
            labels = 5
            g = gates(m)
            states = set(product(range(3*labels),range(m)))
            for signal in (False,True):
                self.assertEqual({tick(s,signal,labels,g) for s in states},states)
            instructions = set()
            for label in range(labels):
                for a in range(3):
                    row = tuple(lap((3*label,x),a,labels,g)[1] for x in range(m))
                    self.assertEqual(row,tuple(g[a](x) for x in range(m)))
                    instructions.add(row)
            identity = tuple(range(m))
            seen = {identity}
            todo = [identity]
            while todo:
                h = todo.pop()
                for row in instructions:
                    z = tuple(row[x] for x in h)
                    if z not in seen:
                        seen.add(z)
                        todo.append(z)
            self.assertEqual(len(seen),factorial(m))

    def test_fixed_length(self):
        for m in range(2,8):
            g = gates(m)+(lambda x:x,lambda x:x)
            current = {tuple(range(m))}
            for n in range(40):
                rows = {tuple(lap((5*(n%3),x),a,3,g)[1] for x in range(m))
                        for a in range(5)}
                current = {tuple(row[x] for x in h) for h in current for row in rows}
                if len(current) == factorial(m):
                    break
            self.assertEqual(len(current),factorial(m))

    def test_parity_barrier(self):
        g = gates(3)
        current = {(0,1,2)}
        for n in range(12):
            rows = {tuple(lap((3*(n%2),x),a,2,g)[1] for x in range(3))
                    for a in range(3)}
            current = {tuple(row[x] for x in h) for h in current for row in rows}
            self.assertEqual(len(current),2 if n == 0 else 3)
            self.assertEqual((0,1,2) in current,n%2==1)

    def test_same_duration_distinct_future(self):
        # Zero and one write different values. The same later swap reads both.
        g = gates(5)
        x,y = (lap((0,0),a,2,g) for a in (0,1))
        self.assertEqual((x,y),((3,0),(3,1)))
        self.assertEqual((lap(x,2,2,g),lap(y,2,2,g)),((0,1),(0,0)))


if __name__ == '__main__':
    unittest.main()
