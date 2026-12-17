from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from unittest import TestCase

from models.square_slab import distance, floor_root


class SlabTest(TestCase):
    def test_distance(self):
        for n in range(2,17):
            for k in range(1,n+1):
                lo, hi = distance(n,k)
                self.assertLessEqual(lo,hi)
                self.assertLess(hi-lo,F(1,10**12))
                if k == n:
                    self.assertEqual(lo,0)
                if 2*k == n:
                    self.assertLessEqual((1+lo)**2,2)
                    self.assertGreaterEqual((1+hi)**2,2)
        self.assertGreater(distance(8,7)[0],F(9367,100000))

    def test_overlapping_sources(self):
        # Three independent bits on a triangle. Each bit reaches two outputs.
        # Exhaust all 16^3 local Boolean rules, including constant rules.
        maps = list(product((0,1),repeat=4))
        inputs = list(product((0,1),repeat=3))
        for a,b,c in product(maps, repeat=3):
            pairs = [(a[2*x+y], b[2*y+z], c[2*z+x]) for x,y,z in inputs]
            for v in (0,1):
                count = pairs.count((v,v,v))
                self.assertLessEqual(count**2, prod(f.count(v) for f in (a,b,c)))
            self.assertLessEqual(min(4,pairs.count((0,0,0)),pairs.count((1,1,1))),2)

    def test_slab_law(self):
        # At a column of seam bonds in a periodic 3 x 4 grid, two independent
        # sectors cover two rows each. Average all vertex masks exactly.
        counts = Counter()
        for g in range(1<<12):
            mask = 0
            for i in range(12):
                for j in (i-2 if i%3 == 2 else i+1, (i+3)%12):
                    mask = (mask<<1) | (((g>>i)^(g>>j))&1)
            counts[mask] += 1
        seam = [sum(1<<(23-2*(3*y+2)) for y in rows)
                for rows in ((0,1),(2,3))]
        cosets = [{m ^ t for m in counts}
                  for t in (0,seam[0],seam[1],seam[0]^seam[1])]
        self.assertEqual(len(set.union(*cosets)),4*len(counts))
        self.assertEqual(set(counts.values()),{2})
        a = floor_root(F(1,2),2,10**12)
        overlap = min(a*a,F(1,2))+min((1-a)**2,F(1,2))
        self.assertLess(abs(1-overlap-distance(4,2)[0]),F(3,10**12))

    def test_reversible_broadcast(self):
        for n in range(3,18):
            for seed in (0,1):
                cells = [seed]+[0]*(n-1)
                parents = [(i,i-1 if i<=n//2 else (i+1)%n) for i in range(1,n)]
                rounds = [[(i,j) for i,j in parents if min(i,n-i)==t]
                          for t in range(1,n//2+1)]
                for stage in rounds:
                    for i,j in stage:
                        cells[i] ^= cells[j]
                self.assertEqual(cells, [seed]*n)
                for stage in reversed(rounds):
                    for i,j in stage:
                        cells[i] ^= cells[j]
                self.assertEqual(cells,[seed]+[0]*(n-1))

    def test_periodic_vortices(self):
        # Exhaust all three-phase assignments on a horizontal 3x3 layer.
        count = 0
        for phases in product(range(3),repeat=9):
            def step(i,j):
                return (phases[j]-phases[i]+1)%3-1
            windings = []
            for i in range(9):
                right = i-2 if i%3 == 2 else i+1
                up, diagonal = (i+3)%9,(right+3)%9
                loop = step(i,right)+step(right,diagonal)-step(up,diagonal)-step(i,up)
                self.assertEqual(loop%3,0)
                windings.append(loop//3)
            self.assertEqual(sum(windings),0)
            self.assertEqual(sum(w%2 for w in windings)%2,0)
            count += int(any(windings))
        self.assertGreater(count,0)
