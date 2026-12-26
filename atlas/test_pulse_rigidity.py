"""Clock propagation and exact preparation counts in the two-layer memory."""
from collections import Counter
from itertools import product
import unittest
from atlas.test_exchange_pulse import PATH, RING, TRIANGLE, histories, step

# A and B mean a blank in the previous and current layer respectively.
def encode(pair):
    return ''.join('A' if x is None else 'B' if y is None else 'S' if x == y else 'D'
                   for x, y in zip(*pair))


def stars(edges):
    return [tuple(i for i, edge in enumerate(edges) if v in edge)
            for v in range(max(max(e) for e in edges)+1)]


def reads(inc, z):
    return tuple(any(z[i] == 'B' for i in row) for row in inc)


def next_state(edges, inc, z):
    pulse = reads(inc, z)
    def slot(s, u, v):
        if s in 'AB':
            return 'S' if s == 'A' else 'A'
        if pulse[u] or pulse[v]:
            return 'D' if s == 'S' else 'S'
        return 'B' if s == 'S' else 'D'
    return ''.join(slot(s, *e) for s, e in zip(z, edges))


def legal(inc, z):
    return all(not {'A','B'} <= {z[i] for i in row} for row in inc)


def edge_status(p, q):
    if p == q:
        return 'BSA'[p]
    return 'D' if 1 in (p, q) else 'S'


def patterns(edges):
    inc = stars(edges)
    for t in product(range(3), repeat=len(inc)):
        if all(any(t[edges[i][0]] == t[edges[i][1]] for i in row) for row in inc):
            yield t, ''.join(edge_status(t[u], t[v]) for u,v in edges)


def check_orbits(test, edges):
    inc = stars(edges)
    observed = {}
    seen = set()
    for word in product('ABSD', repeat=len(edges)):
        z = ''.join(word)
        if z in seen or not legal(inc, z):
            continue
        run = []
        while z not in seen:
            seen.add(z)
            run.append(z)
            z = next_state(edges, inc, z)
        test.assertEqual(z, run[0])
        signals = list(zip(*(reads(inc, x) for x in run)))
        def clock(trace):
            return len(trace) % 3 == 0 and trace[:3].count(True) == 1 and (
                trace == trace[:3] * (len(trace)//3))
        if any(map(clock, signals)):
            test.assertTrue(all(map(clock, signals)))
            test.assertEqual(len(run), 3)
            for k, state in enumerate(run):
                observed[state] = tuple((s.index(True)-k) % 3 for s in signals)
    predicted = list(patterns(edges))
    test.assertEqual(len(predicted), len(observed))
    test.assertEqual(observed, {z: t for t, z in predicted})
    return len(seen), len(observed)


class PulseRigidityTest(unittest.TestCase):
    def test_raw_projection_and_equal_multiplicity(self):
        for edges in (PATH, RING[:3], TRIANGLE, RING, PATH*2):
            inc = stars(edges)
            counts = Counter()
            for x, y in histories(edges, 1):
                z = encode((x,y))
                counts[z] += 1
                self.assertTrue(legal(inc,z))
                self.assertEqual(encode(step(edges,x,y)), next_state(edges,inc,z))
            self.assertEqual(set(counts.values()), {2**len(edges)})

    def test_all_path_orbits(self):
        prev, size = 1, 4
        for m in range(1, 9):
            edges = tuple((i,i+1) for i in range(m))
            self.assertEqual(check_orbits(self,edges), (size, 2**m + (-1)**(m+1)))
            prev, size = size, 3*size + 2*prev

    def test_mixed_graphs(self):
        for edges in (TRIANGLE, RING, RING+((0,2),), PATH*2,
                      ((0,1),(0,2),(0,3),(3,4),(3,5)),
                      tuple((i,(i+1)%6) for i in range(6))):
            check_orbits(self,edges)

    def test_disconnected_counterexample(self):
        edges = ((0,1),(2,3))
        inc = stars(edges)
        z = 'BD'
        trace = []
        for _ in range(6):
            trace.append(reads(inc,z))
            z = next_state(edges,inc,z)
        self.assertEqual([x[0] for x in trace], [True,False,False]*2)
        self.assertFalse(any(x[2] for x in trace))

    def test_local_veto(self):
        edges = RING+((0,2),)
        inc = stars(edges)
        for z in product('ABSD', repeat=5):
            if not legal(inc,z):
                continue
            y = next_state(edges,inc,z)
            for row in inc:
                if all(z[i]=='D' for i in row):
                    self.assertTrue(all(y[i]!='B' for i in row))
