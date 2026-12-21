"""Independent orbit and worst-case phase checks by finite enumeration."""
from itertools import combinations, product
from math import gcd
import unittest


def add(x,y,m):
    return tuple((i+j)%m for i,j in zip(x,y))


def orbit(edges,m):
    zero = (0,)*4
    steps = [tuple(int(i in e) for i in range(4)) for e in edges]
    seen = {zero}
    stack = [zero]
    while stack:
        x = stack.pop()
        for v in steps:
            y = add(x,v,m)
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def period(H,v,m):
    x = v
    for k in range(1,m+1):
        if x in H:
            return k
        x = add(x,v,m)
    raise AssertionError("missing return")


class RecordDrive(unittest.TestCase):
    def test_chain_and_star(self):
        for edges,D in [([(0,1),(1,2),(2,3)],1), ([(0,1),(0,2),(0,3)],4)]:
            H = orbit(edges,8)
            self.assertEqual(len(H),512)
            self.assertEqual(period(H,(1,)*4,8),D)
            q = 8//D
            labels = {}
            for t in range(16):
                for x in H:
                    y = add(x,(t,)*4,8)
                    key = (t//D % q,y)
                    self.assertEqual(labels.setdefault(key,t%8),t%8)
            self.assertEqual(len(labels),4096)
            self.assertIn(((-D)%8,)*4,H)

    def test_general_drives(self):
        cases = 0
        for mask in range(64):
            edges = [e for i,e in enumerate(combinations(range(4),2)) if mask >> i & 1]
            H2 = orbit(edges,2)
            if len(H2)!=8:
                continue
            cases += 1
            c = next((s for s in product((-1,1),repeat=4)
                      if all(s[i]!=s[j] for i,j in edges)),None)
            for m in (2,3,4,5):
                H = orbit(edges,m)
                for v in product(range(m),repeat=4):
                    if c:
                        r = sum(a*b for a,b in zip(c,v))
                        D = m//gcd(m,r)
                    else:
                        D = 2 if m%2==0 and sum(v)%2 else 1
                    self.assertEqual(period(H,v,m),D)
        self.assertEqual(cases,38)
