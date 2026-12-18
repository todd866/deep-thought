import unittest
from math import cos, pi
from random import Random
from atlas.behavior_loop import betti, distances, scores


class BehaviorLoop(unittest.TestCase):
    def test_modular_machine(self):
        # Uniform last digit enumerates the entire common-shift distribution,
        # irrespective of earlier suffix digits.
        from atlas.stream_reader import read
        rng = Random(642)
        for width in (44,64):
            suffix = [rng.randrange(width) for _ in range(45)]
            rows = [[read([s]+suffix+[t],width) for t in range(width)]
                    for s in range(width)]
            rng.shuffle(rows)
            d = distances(rows)
            for r in (.06,.15,.4,.6):
                self.assertEqual(betti(d,r),(1,1))

    def test_scrambled_responses(self):
        rng = Random(612)
        angles = [2*pi*(j+.37)/2400 for j in range(2400)]
        rows = []
        for i in range(24):
            row = [1 if cos(x+2*pi*i/24) > 0 else -1 for x in angles]
            for j in rng.sample(range(len(row)), 4):
                row[j] *= -1
            rows.append(row)
        rows += [rows[0][:], [1]*len(angles)]
        rng.shuffle(rows)
        selected = [row for row,s in zip(rows,scores(angles,rows)) if s >= .99]
        self.assertEqual(len(selected), 25)
        d = distances(selected)
        for r in (.11,.2,.33,.47,.6):
            self.assertEqual(betti(d,r),(1,1))
        self.assertEqual(betti(d,.02),(24,0))
        self.assertEqual(betti(d,.8),(1,0))
        # Keeping the constant responder fills the loop by a cone.
        self.assertEqual(betti(distances(rows),.6),(1,0))

    def test_perturbed_metric(self):
        rng = Random(417)
        for n in range(8, 40):
            points = [2*(i+rng.uniform(-.2,.2))/n for i in range(n)]
            d = [[0.]*n for _ in points]
            for i,x in enumerate(points):
                for j,y in enumerate(points[:i]):
                    diff = abs(x-y)
                    d[i][j] = d[j][i] = min(diff,2-diff)+rng.uniform(-.03,.03)
            for r in (.45, .55, .63):
                self.assertEqual(betti(d,r),(1,1))

    def test_confidence_window(self):
        from cmath import exp
        from atlas.behavior_loop import probe_window
        z = [exp(2j*pi*j/64) for j in range(64)]+[0j]
        self.assertIsNone(probe_window(z, 1000))
        lo, hi = probe_window(z, 10**7)
        self.assertLess(lo,.4)
        self.assertGreater(hi,.4)
        self.assertIsNone(probe_window(z[:12],10**7))
        self.assertIsNone(probe_window([0j]*50,10**7))

    def test_triangle_boundary(self):
        d = [[min(abs(i-j),6-abs(i-j))/3 for j in range(6)] for i in range(6)]
        self.assertEqual(betti(d,.66),(1,1))
        self.assertEqual(betti(d,2/3),(1,0))
