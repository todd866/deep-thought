import unittest
from itertools import product
from telescope import pulse,prefix,least_initial,modular


class TelescopeTests(unittest.TestCase):
    def test_modular(self):
        for m in range(1,257):
            x=modular(pulse,512,m)
            self.assertEqual(x[:129],modular(pulse,128,m))
            for i,t in enumerate(x[:-1]):
                self.assertTrue(0<=t<m)
                self.assertEqual((t-pulse(i)-2*x[i+1])%m,0)

    def test_minimum(self):
        for bits in product((0,1),repeat=7):
            b=bits.__getitem__
            for d in (1,2,3,6):
                xs=[prefix(b,len(bits),end,d) for end in range(-d-1,2)]
                self.assertEqual(least_initial(b,len(bits),d),min(abs(x[0]) for x in xs))
                for x in xs:
                    self.assertEqual([a-2*c for a,c in zip(x,x[1:])],[d*i for i in bits])

    def test_same_finite_record(self):
        for n in (0,1,7,19,128):
            cutoff=lambda i: pulse(i) if i<n else 0
            self.assertEqual(prefix(pulse,n),prefix(cutoff,n+500)[:n+1])
            self.assertEqual(least_initial(cutoff,n+500),prefix(pulse,n)[0])
