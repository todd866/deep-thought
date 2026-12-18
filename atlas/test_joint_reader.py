from itertools import product, combinations
from math import pi, cos, fsum, sin, log2
import unittest
from atlas.joint_reader import bins_contrast, joint_contrast, signal, protocol, local_ceiling
from atlas.parity_ledger import crossover


class JointReader(unittest.TestCase):
    def test_gate(self):
        m = 32768
        values = [signal(2*pi*(i+.5)/m) for i in range(m)]
        self.assertAlmostEqual(fsum(map(abs, values))/m, joint_contrast())
        self.assertLessEqual(max(map(abs, values)), .900000001)

    def test_adaptive_tree(self):
        # After the first answer even the order of the next two queries changes.
        n = 8
        grid = range(n)
        worlds = list(product(grid, repeat=3))
        weight = {w: signal(2*pi*sum(w)/n) for w in worlds}
        for path in product((-1, 1), repeat=3):
            order = (0, 1, 2) if path[0] == 1 else (0, 2, 1)
            def signs(w):
                return [s*(1 if (w[j]+sum(path[:i])) % n < n//2 else -1)
                        for i,(j,s) in enumerate(zip(order,path))]
            leaf = [w for w in worlds if min(signs(w)) == 1]
            self.assertEqual(len(leaf), len(worlds)//8)
            self.assertAlmostEqual(fsum(weight[w] for w in leaf)/len(leaf),
                fsum(weight[w]*a*b*c for w in worlds for a,b,c in [signs(w)])/len(worlds))

    def test_arc_bound(self):
        for m in range(2, 10):
            for k in range(1, m+1):
                for subset in combinations(range(m), k):
                    for h in (1, 3):
                        # Integrate the harmonic over each selected grid interval.
                        z = sum(complex(cos(h*2*pi*j/m),sin(h*2*pi*j/m)) for j in subset)
                        mean = abs(z)*abs(sin(h*pi/m))/(k*h*pi/m)
                        self.assertLessEqual(mean, sin(pi*k/m)/(pi*k/m)+1e-12)

    def test_midpoint_bins(self):
        for n in (3, 6, 64):
            for m in (4, 8, 32, 64):
                x = pi/m
                sums = [(2*j+1)*x for j in range(m)]
                def harmonic(k):
                    return (sin(k*x)/(k*x))**n * fsum(
                        (1 if cos(t)>0 else -1)*cos(k*t) for t in sums)/m
                self.assertAlmostEqual(.9*(9*harmonic(1)-harmonic(3))/8,
                                       bins_contrast(n, m))

    def test_bit_budget(self):
        target = 1-2*crossover()
        for n in (3, 10, 64, 100, 1000, 10**6):
            bits, floor = protocol(n)
            self.assertGreater(floor, target)
            self.assertLessEqual(bits, n*(4+.5*log2(n)))
            depth = (.5*n*log2(n)-log2(3)) // 1
            if depth >= 0:
                self.assertLess(local_ceiling(n, depth), target)
