"""Build the expanded context chain and check exact edge flows and period."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import gcd
import unittest


def cyclic(s, n):
    text = s*(1+n//len(s)+1)
    return Counter(text[i:i+n] for i in range(len(s)))


def expand(counts, n, widen=False):
    v = '1'*(n-1)
    a, b = counts[v+'1'], counts[v+'0']
    assert a and b
    m, rem = divmod(a, b)
    if rem:
        weights = {m: b-rem, m+1: rem}
    elif widen:
        weights = {m-1: F(b, 4), m: F(b, 2), m+1: F(b, 4)}
    else:
        weights = {m: b}
    edges = Counter()
    for word, mass in counts.items():
        if word[:-1] != v:
            edges[((word[:-1], 0), (word[1:], 0), word)] += mass
    for d, w in weights.items():
        for i in range(d):
            edges[((v, i), (v, i+1), v+'1')] += w
        edges[((v, d), ((v+'0')[1:], 0), v+'0')] += w
    return edges


def period(edges):
    adj = defaultdict(set)
    for x, y, _ in edges:
        adj[x].add(y)
    origin = next(iter(adj))
    dist, todo = {origin: 0}, [origin]
    p = 0
    while todo:
        x = todo.pop()
        for y in adj[x]:
            if y not in dist:
                dist[y] = dist[x]+1
                todo.append(y)
            p = gcd(p, dist[x]+1-dist[y])
    assert set(dist) == set(adj)
    return p


class Mix(unittest.TestCase):
    def check_flow(self, edges, counts):
        incoming, outgoing, observed = Counter(), Counter(), Counter()
        for (x, y, word), w in edges.items():
            self.assertGreater(w, 0)
            self.assertEqual((x[0], y[0]), (word[:-1], word[1:]))
            outgoing[x] += w
            incoming[y] += w
            observed[word] += w
        self.assertEqual(incoming, outgoing)
        self.assertEqual(observed, counts)

    def test_three_cases(self):
        for s, n, expected in [('01111', 3, 5), ('0011', 2, 1), ('0111011', 3, 1)]:
            counts = cyclic(s, n)
            self.assertEqual(period(expand(counts, n)), expected)
            self.assertEqual(period(expand(counts, n, True)), 1)

    def test_small_cycles(self):
        for length in range(2, 11):
            for prefix in product('01', repeat=length-1):
                s = '0'+''.join(prefix)
                for n in range(2, 7):
                    counts = cyclic(s, n)
                    a, b = counts['1'*n], counts['0'+'1'*(n-1)]
                    if not a:
                        continue
                    for widen in (False, True):
                        edges = expand(counts, n, widen)
                        self.check_flow(edges, counts)
                        if widen or a % b:
                            self.assertEqual(period(edges), 1)
                        v = '1'*(n-1)
                        cap = n-1+max(x[1] for x, _, _ in edges if x[0] == v)
                        self.assertEqual(cap, n-1+(a+b-1)//b+int(widen and a%b == 0))


if __name__ == '__main__':
    unittest.main()
