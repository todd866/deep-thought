from fractions import Fraction as F
import unittest

if __package__:
    from . import square_direction as bank, square_network as net
else:
    import square_direction as bank, square_network as net


def single(xs, h):
    out = {}
    for x in xs:
        for w,p in bank.law((1+x)/4, (1-x)/4, 2, h/2, range(3)).items():
            out[w] = out.get(w, 0)+p/2
    return out


def joint(a, b, mixture):
    out = {}
    for u,v,p in mixture:
        for x, px in single(a,u).items():
            for y, py in single(b,v).items():
                out[x,y] = out.get((x,y), 0)+p*px*py
    return out


class NetworkTests(unittest.TestCase):
    banks = [(F(3,10), F(4,10)), (F(12,25), F(7,50)), (F(0), F(1,2))]

    def test_likelihood_formula(self):
        for xs in self.banks:
            m, r = sum(xs)/2, sum(x*x for x in xs)/2
            for h in (F(0), F(1, 19), -F(1, 12)):
                u, v, w = 3*abs(h)/4, (abs(h)+h*m)/8, (3*abs(h)+h*m)/8
                z = (1-r)/16
                expected = ((9+r)/16-u, u, F(1,8)+v, z-v, F(1,4)-z-w, w,
                            abs(h)/4, z-abs(h)/4)
                dist = single(xs,h)
                self.assertEqual(tuple(dist.get(tuple(map(int, format(i, "03b"))), 0)
                                       for i in range(8)), expected)

    def test_triangle(self):
        mixing = [(F(1,20), F(1,11), F(2,7)), (-F(1,12), -F(1,25), F(4,7)),
                  (F(0), F(0), F(1,7))]
        pairs = {}
        for i,j in ((0,1), (1,2), (2,0)):
            r,s,p = net.edge(joint(self.banks[i], self.banks[j], mixing))
            self.assertEqual((r,s), (F(1,8), F(1,8)))
            pairs[i,j] = p
        self.assertEqual(net.solve(dict.fromkeys(range(3), F(1,8)), pairs),
                         {i:(sum(xs)/2)**2 for i,xs in enumerate(self.banks)})

    def test_even_cycle_whole_law_ambiguity(self):
        a,b = self.banks[:2]
        h = F(1,10)
        mix = [(h,h,F(1,2)), (-h,-h,F(1,2))]
        ab = joint(a,b,mix)
        self.assertEqual(ab, joint(b,a,mix))
        self.assertNotEqual(joint(a,a,mix), joint(b,b,mix))
        p = net.edge(ab)[2]
        edges = {(i,(i+1)%4): p for i in range(4)}
        r = dict.fromkeys(range(4), F(1,8))
        self.assertEqual(net.solve(r, edges), dict.fromkeys(range(4)))
        edges[0,1] += F(1,1000)
        with self.assertRaisesRegex(ValueError, "even cycle"):
            net.solve(r, edges)

    def test_incompatible_odd_cycles(self):
        pairs = {(0,1):1, (1,2):1, (2,0):1, (0,3):1, (3,4):1, (4,0):2}
        with self.assertRaisesRegex(ValueError, "odd cycles"):
            net.solve(dict.fromkeys(range(5), 1), pairs)

    def test_direction_errors(self):
        a,b = self.banks[:2]
        h = F(1,10)
        with self.assertRaisesRegex(ValueError, "simultaneous"):
            net.edge(joint(a,b,[(h,F(0),F(1))]))
        self.assertEqual(net.edge(joint(a,b,[(h,h,F(1,2)),(h,-h,F(1,2))]))[2], 0)
