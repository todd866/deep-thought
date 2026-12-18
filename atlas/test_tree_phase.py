import unittest
from math import pi
from cmath import exp
from atlas.tree_phase import tree, row, rate, feature, initial, first_row


class Tree(unittest.TestCase):
    def test_local_action(self):
        for d in (1,2,3,4,5,8,13,14):
            nodes, leaves = tree(d)
            h = max(map(len,leaves))
            self.assertEqual(len(leaves),2*d+1)
            self.assertLess(3**h,3*(2*d+1))
            for v in nodes:
                r = rate(h,v)
                for a in (0, .31, pi, -2*pi/3):
                    for x in leaves:
                        p = row(h,leaves,x,v,a)
                        self.assertGreaterEqual(min(p),0)
                        self.assertAlmostEqual(sum(p),1)
                        for u in nodes:
                            z = sum(t*feature(u,y) for t,y in zip(p,leaves))
                            scale = (r*exp(1j*a) if u == v else
                                     (1-2*r)/3 if u[:len(v)] == v else 1)
                            self.assertAlmostEqual(z,scale*feature(u,x))

    def test_both_orders(self):
        for d in (1,2,4,5,13):
            nodes, leaves = tree(d)
            h = max(map(len,leaves))
            b = 3**h-1
            p = [initial(h,x) for x in leaves]
            self.assertAlmostEqual(sum(p),1)
            angles = {v:0 for v in nodes}
            for m,order in enumerate((nodes,nodes[::-1]),1):
                for i,v in enumerate(order):
                    a = (i+1)*.37
                    angles[v] += a
                    if m == 1 and i == 0:
                        p = first_row(h,leaves,v,a)
                        self.assertAlmostEqual(sum(p),1)
                        continue
                    rows = [row(h,leaves,x,v,a) for x in leaves]
                    p = [sum(s*t for s,t in zip(p,col)) for col in zip(*rows)]
                for v in nodes:
                    z = sum(t*feature(v,x) for t,x in zip(p,leaves))
                    z *= exp(-1j*angles[v])
                    self.assertAlmostEqual(z.imag,0)
                    self.assertGreaterEqual(z.real+1e-14,2/b**(m+1))

    def test_direct_write(self):
        from atlas.tree_phase import write_row
        for d in (1,2,3,4,5,12,13,14):
            nodes, leaves = tree(d)
            h = max(map(len,leaves))
            b = 3**h-1
            for phase in (pi, .79, -1.1):
                # All ancestors minimise the mass reaching child zero at pi.
                p = [1.]+[0.]*(len(leaves)-1)
                for m in (1,2):
                    step = write_row if m == 1 else row
                    for v in nodes:
                        rows = [step(h,leaves,x,v,phase) for x in leaves]
                        for probs in rows:
                            self.assertAlmostEqual(sum(probs),1)
                            self.assertGreaterEqual(min(probs),0)
                        p = [sum(s*t for s,t in zip(p,col)) for col in zip(*rows)]
                    for v in nodes:
                        z = sum(t*feature(v,x) for t,x in zip(p,leaves))
                        z *= exp(-1j*m*phase)
                        self.assertAlmostEqual(z.imag,0)
                        self.assertGreaterEqual(z.real+1e-14,b**(-m))
                        if not v or phase == pi and not any(v):
                            self.assertAlmostEqual(z.real,b**(-m))
            if d in (1,4,13):
                self.assertEqual(b,2*d)

    def test_block_fourier(self):
        from atlas.tree_phase import block_row
        for d in range(1,14):
            n = 2*d+1
            for angles in ([pi]*d, [.43*j for j in range(d)]):
                for old in range(n):
                    p = block_row(old,angles)
                    self.assertAlmostEqual(sum(p),1)
                    self.assertGreaterEqual(min(p),0)
                    for j,a in enumerate(angles,1):
                        expected = exp(1j*(a+2*pi*j*old/n))/(2*d)
                        self.assertAlmostEqual(sum(t*exp(2j*pi*j*s/n)
                                                   for s,t in enumerate(p)),expected)

    def test_root_last_erases_descendants(self):
        from atlas.tree_phase import write_row
        nodes, leaves = tree(4)
        p = [1.]+[0.]*(len(leaves)-1)
        for v in reversed(nodes):
            rows = [write_row(2,leaves,x,v,.4) for x in leaves]
            p = [sum(s*t for s,t in zip(p,col)) for col in zip(*rows)]
        for v in nodes[1:]:
            self.assertAlmostEqual(sum(t*feature(v,x) for t,x in zip(p,leaves)),0j)
