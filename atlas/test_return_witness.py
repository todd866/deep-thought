from itertools import product
from unittest import TestCase
from atlas.return_witness import chain, check, prefixes, search, spread
from atlas.test_echo_band import trace


class ReturnWitness(TestCase):
    def test_small_words(self):
        for bits in product((0,1),repeat=7):
            p = prefixes(bits)
            for k in range(4):
                for c in range(k+1):
                    w = search(p,k,c)
                    if w is not None:
                        self.assertTrue(check(p,k,c,*w))
                        n,i,j = w
                        for num,den in [(0,1),(3,7),(1,1)]:
                            a = abs(c*den-k*num)
                            errors = [abs((p[t+n+k]-p[t])*den-(n+k)*num)
                                      for t in (i,j)]
                            errors += [abs((p[t+n]-p[t+k])*den-(n-k)*num)
                                       for t in (i,j)]
                            self.assertGreaterEqual(2*(max(errors)-a),den)

    def test_shifted_and_matched(self):
        for d,depth in ((0,2),(.125,4)):
            bits = list(trace(20000,d))
            p = prefixes(bits)
            steps = list(chain(bits,430677,1000000))
            self.assertEqual(len(steps),depth)
            for k,c,n,i,j,start,size in steps:
                self.assertTrue(check(p,k,c,n,i,j))
                self.assertFalse(check(p,k,c,n,j,i))
            lo,hi = spread(p,4784)
            if d:
                self.assertEqual((lo,hi),((2053,5679),(2067,11047)))
            else:
                self.assertEqual(hi[0]-lo[0],1)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            prefixes([0,2])
        with self.assertRaises(ValueError):
            spread([0,1],2)
        self.assertFalse(check([0,1],0,0,1,-1,0))
