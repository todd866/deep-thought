from fractions import Fraction as F
from itertools import product
from math import prod
from unittest import TestCase

from models.square_frame import OUTCOMES, components
from models.square_flux import P, Z, STEPS, blocks, children, weight


class FluxTest(TestCase):
    def test_channel_and_erasure(self):
        rows = [components(o, 1) for o in OUTCOMES]
        for x,y,a,b in OUTCOMES:
            u,v = components((x,y,a,b), 1)
            self.assertEqual(components((-x,y,-a,b), 1), (u,-v))
            self.assertGreater(u, abs(v))
        for j in range(-20, 21):
            m = F(j,20)
            eta = (1-m*m)*sum(b*b/(a+m*b) for a,b in rows)
            self.assertLessEqual(eta, P)
            if j == 0:
                self.assertEqual(eta, P)

    def test_rows(self):
        for sign in (-1,1):
            mean = second = 0
            for seq in product([components(o,1) for o in OUTCOMES], repeat=3):
                base = prod(a for a,b in seq)
                score = prod(b/a for a,b in seq)
                mass = base*(1+sign*score)
                mean += mass*score
                second += mass*score**2
            self.assertEqual(mean, sign*P**3)
            self.assertEqual(second, P**3)

    def test_walk(self):
        for d in STEPS:
            self.assertGreater(weight(d), 0)
            self.assertLessEqual(children(d), weight(d))
        self.assertEqual(blocks(8,8), (5435453, 272555168))

    def test_all_subgraphs(self):
        # Edge i points right from vertex i, i+9 points down.
        edges = [(i, i-2 if i%3 == 2 else i+1) for i in range(9)]
        edges += [(i, (i+3)%9) for i in range(9)]
        seam = sum(1<<i for i in (2,5,8))
        # Ambiguous iff some vertex assignment reproduces the seam on the subset.
        ambiguous = bytearray(1<<18)
        for g in range(1<<8):
            cut = sum((((g>>u)^(g>>v))&1)<<e for e,(u,v) in enumerate(edges))
            ambiguous[((1<<18)-1) ^ seam ^ cut] = 1
        # Detectable iff some even subgraph crosses the seam oddly.
        visible = bytearray(1<<18)
        boundary = [0]*(1<<18)
        for mask in range(1,1<<18):
            bit = mask & -mask
            u,v = edges[bit.bit_length()-1]
            boundary[mask] = boundary[mask^bit] ^ (1<<u) ^ (1<<v)
            if not boundary[mask] and (mask & seam).bit_count()%2:
                visible[mask] = 1
        for e in range(18):
            bit = 1<<e
            for mask in range(1<<18):
                if mask & bit:
                    ambiguous[mask^bit] |= ambiguous[mask]
                    visible[mask] |= visible[mask^bit]
        self.assertEqual(visible, bytearray(1-v for v in ambiguous))
        # Exact independent erasure probability compared with the walk bound.
        counts = [0]*19
        for mask, indicator in enumerate(visible):
            counts[mask.bit_count()] += indicator
        self.assertEqual(counts[:4], [0,0,0,3])
        chance = sum(c*P**i*(1-P)**(18-i) for i,c in enumerate(counts))
        self.assertLessEqual(chance, 3*P/Z**2)

    def test_closed_surfaces(self):
        # Periodic 2x2x2 cubical complex. Bits of v are x,y,z coordinates.
        def cell(v, axis):
            return 1 << (3*v+axis)

        pivots = {}
        kernel = [0]
        for v,d in product(range(8), range(3)):
            i,j = sorted({0,1,2}-{d})
            boundary = (cell(v,i) ^ cell(v,j) ^ cell(v^(1<<i),j)
                        ^ cell(v^(1<<j),i))
            faces = cell(v,d)
            while boundary:
                key = boundary.bit_length()
                if key not in pivots:
                    pivots[key] = boundary, faces
                    break
                b,f = pivots[key]
                boundary ^= b
                faces ^= f
            else:
                kernel += [s^faces for s in kernel]
        self.assertEqual(len(set(kernel)), 1024)
        twist = cell(0,2) | cell(4,2)
        detects = {s for s in kernel if (s & twist).bit_count()%2}
        self.assertEqual(len(detects), 512)
        self.assertEqual(min(s.bit_count() for s in detects), 4)
        for v in range(8):
            cube = sum(cell(v,d) | cell(v^(1<<d),d) for d in range(3))
            self.assertIn(cube, kernel)
            self.assertFalse(any(s & cube == s for s in detects))
        for base in (0,4):
            self.assertIn(sum(cell(v,2) for v in range(base,base+4)), detects)
