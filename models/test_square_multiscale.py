from fractions import Fraction as F
from math import comb
from unittest import TestCase

from models.square_multiscale import bounds,ceiling_squared,profile,projection


class MultiscaleTest(TestCase):
    def test_partial_signals(self):
        for n in range(1,14):
            for width in range(1,n+2):
                for blocks in range(1,(n+1)//width+1):
                    energy = 0
                    for t in range(1,n+2):
                        row = [comb(n,n+1-t+i) if i<t else 0 for i in range(n+1)]
                        for start in range(0,blocks*width,width):
                            energy += sum(row[start:start+width])**2
                    self.assertEqual(projection(n,width,blocks),F(energy,width*comb(2*n,n)))

    def test_tree_and_details(self):
        leaves = [""]
        kept = {}
        for level in range(12):
            count = {3:22,5:22,6:44,10:1032,11:2979}.get(level,0)
            self.assertGreaterEqual(len(leaves),count)
            if count:
                kept[level] = leaves[:count]
            leaves = [w+c for w in leaves[count:] for c in "XYZ"]
        self.assertFalse(leaves)
        self.assertEqual(sum(map(len,kept.values())),2*2049+1)
        self.assertEqual(sum(F(len(words),3**k) for k,words in kept.items()),1)
        energies = profile()
        self.assertTrue(all(v>0 for v in energies.values()))
        self.assertEqual(sum(energies.values()),2049)

    def test_scalar_ceiling(self):
        for n in range(1,12):
            for h in (1,3,4,5):
                eps = F(1,1000)
                exact = sum(comb(n,k)**2*(1-eps)**(2*h*(k+1))
                            for k in range(n+1))/comb(2*n,n)
                self.assertLessEqual(exact,ceiling_squared(n,h,eps))

    def test_strict_order(self):
        rows = list(bounds())
        self.assertTrue(all(0<lo<hi<1 for lo,hi in rows))
        self.assertEqual([(int(lo*10**6),-(-hi*10**6//1)) for lo,hi in rows],
                         [(989567,989809),(990916,991838),(992423,993873)])
        self.assertTrue(all(a[1] < b[0] for a,b in zip(rows,rows[1:])))
