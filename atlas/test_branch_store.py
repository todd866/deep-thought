"""Full mirrored walks vs a killed radial chain and the Lean bounds."""
from itertools import product
from unittest import TestCase


def edges(b, depth):
    # Tuple prefix is the parent. The empty tuple is the unique centre.
    graph = {(): []}
    for level in range(depth):
        for suffix in product(range(b), repeat=level):
            for sign in (-1, 1):
                v = (sign,) + suffix
                graph[v] = [v[:-1]]
                graph[v[:-1]].append(v)
    return graph


def walk(graph, prob, p):
    return {i: (1-p*len(adj))*prob[i]+p*sum(prob[j] for j in adj)
            for i, adj in graph.items()}


def radial(b, values):
    return [0.] + [(values[i-1]+b*values[min(i+1, len(values)-1)])/(1+b)
                   for i in range(1, len(values))]


class BranchStore(TestCase):
    def bounds(self, b, depth, n, signal):
        D = (b+1)*sum(b**i for i in range(depth))
        self.assertGreaterEqual(signal+1e-12, (1-1/b)*(1-1/D)**n)
        self.assertLessEqual(signal, D/(n+1)+1e-12)
        if 2*n <= D:
            self.assertGreaterEqual(signal, .25)

    def test_crossings(self):
        for b in (2, 3):
            for depth in (1, 2, 3, 4):
                graph = edges(b, depth)
                prob = {i: float(i == (1,)) for i in graph}
                killed = prob.copy()
                values = [0.]+[1.]*depth
                for n in range(350):
                    signed = sum(i[0]*v for i, v in prob.items() if i)
                    self.assertAlmostEqual(sum(prob.values()), 1.)
                    self.assertAlmostEqual(signed, sum(killed.values()))
                    self.assertAlmostEqual(signed, values[1])
                    self.bounds(b, depth, n, signed)
                    prob = walk(graph, prob, 1/(b+1))
                    killed = walk(graph, killed, 1/(b+1))
                    killed[()] = 0.
                    values = radial(b, values)
                self.assertGreater(prob[(-1,)], 0.)

    def test_large_depth(self):
        b, depth = 2, 12
        values = [0.]+[1.]*depth
        for n in range(20001):
            self.bounds(b, depth, n, values[1])
            values = radial(b, values)

    def test_weighted_port(self):
        # Two states with unequal forward/backward transition probabilities.
        a, c, p = .75, .05, .2
        u, v = 1., 1.
        for n in range(400):
            self.assertLessEqual((n+1)*p*u, 1+a/c)
            if n == 20:
                self.assertGreater((n+1)*p*u, 2)  # raw state count would fail
            u, v = (1-p-a)*u+a*v, c*u+(1-c)*v

    def test_reversible_swaps(self):
        for b in (2, 3):
            graph = edges(b, 4)
            colours = range(b+1)
            swaps = [{v: v for v in graph} for _ in colours]
            for v, neighbours in graph.items():
                free = (c for c in colours if swaps[c][v] == v)
                for child in neighbours:
                    if len(child) > len(v):
                        c = next(free)
                        swaps[c][v], swaps[c][child] = child, v
            for v, neighbours in graph.items():
                self.assertCountEqual([s[v] for s in swaps],
                                      neighbours + [v]*(b+1-len(neighbours)))
                for s in swaps:
                    self.assertEqual(s[s[v]], v)
            for history in product(colours, repeat=6):
                v = (1,)
                for c in history:
                    v = swaps[c][v]
                for c in reversed(history):
                    v = swaps[c][v]
                self.assertEqual(v, (1,))
