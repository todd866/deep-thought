from cmath import exp
from math import pi
from random import Random
import unittest
from atlas.phase_decoder import decode, rotated_error
from atlas.stream_reader import retention


class Decoder(unittest.TestCase):
    def test_scrambled(self):
        rng = Random(6701)
        m, w = 11, 12
        labels = [rng.sample(range(w+1),w+1) for _ in range(m+1)]
        steps = []
        for a,b in zip(labels, labels[1:]):
            step = {a[s]: [b[(s+k)%w] for k in range(w)] for s in range(w)}
            step[a[w]] = [b[w]]*w
            steps.append(step)
        final = {labels[m][s]: exp(2j*pi*s/w) for s in range(w)}
        final[labels[m][w]] = 0j
        tables = decode(steps, final)
        for i,table in enumerate(tables):
            for s in range(w):
                ideal = retention(w)**(m-i)*exp(2j*pi*s/w)
                self.assertLess(abs(table[labels[i][s]]-ideal), 1e-12)
            self.assertEqual(table[labels[i][w]], 0j)

    def test_variance_arbitrary_tables(self):
        rng = Random(190)
        for w in (2,3,7):
            states = range(5)
            steps = [{s: rng.choices(states,k=w) for s in states} for _ in range(6)]
            final = {s: rng.random()*exp(2j*pi*rng.random()) for s in states}
            tables = decode(steps, final)
            for i,step in enumerate(steps):
                for s,row in step.items():
                    base = tables[i][s]
                    nxt = [tables[i+1][dest] for dest in row]
                    cost = sum(rotated_error(base,z,k,w) for k,z in enumerate(nxt))/w
                    self.assertAlmostEqual(cost, sum(abs(z)**2 for z in nxt)/w-abs(base)**2)
                    self.assertGreaterEqual(cost, -1e-12)

    def test_scaling_control(self):
        # Perfectly reversible modular shifts need not give vanishing phase error.
        for w in (32,64,128):
            self.assertGreater(1-retention(w)**(w*w), .7)
            self.assertLess(1-retention(w*w)**(w*w), .002)
