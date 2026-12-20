"""Integer-grid tests use doubled inequalities, avoiding float comparisons."""
from itertools import combinations_with_replacement, product
from unittest import TestCase


def decode(curve, rank, d, error):
    n = len(curve)-1
    m = 4*error//d
    if n <= m+2:
        return n*d
    for i in range(n-m):
        if 2*(curve[i]-curve[i+m+1]) < (2*rank+1)*(m+1)*d:
            return (2*i+m)*d
    return (2*n-m)*d


class TestStairs(TestCase):
    def test_upper_doubled(self):
        n, d = 5, 8
        for xs in combinations_with_replacement(range(0,n*d+1,5),3):
            clean = [sum(max(x-i*d,0) for x in xs) for i in range(n+1)]
            for error in range(8):
                for signs in product((-1,1),repeat=n+1):
                    curve = [v+error*s for v,s in zip(clean,signs)]
                    for k,x in enumerate(reversed(xs)):
                        self.assertLessEqual(abs(decode(curve,k,d,error)-2*x),
                                             min(n,4*error//d+2)*d)

    def test_lower_midpoint(self):
        # n+1=100, b=L/200. Test every step, including saturation.
        n, d = 99, 200
        for m in range(12):
            j = min(10,m+2)
            length = j*d
            b = j
            u = [length-b]*(n+1)+[0]*n
            v = [length]*n+[b]*(n+1)
            self.assertEqual(u[n]-v[n],length-2*b)
            for i in range(12):
                a,c = [sum(max(x-i*d,0) for x in w) for w in (u,v)]
                self.assertLessEqual(2*abs(a-c),m*d)
