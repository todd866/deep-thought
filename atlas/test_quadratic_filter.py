"""Check the phase filter in the original site coordinates."""
import unittest
from collections import defaultdict
from fractions import Fraction as Q
from atlas.check_pair_witness import FLAG, WORDS, I, J, certify


class QuadraticFilter(unittest.TestCase):
    def test_filter_in_original_coordinates(self):
        groups = defaultdict(list)
        positions = (0, 4, 1, 6, 2, 5)
        for i in FLAG:
            d = [(x-y)//2 for x,y in zip(WORDS[I], WORDS[i])]
            code = sum((1+30*j+28*j*j)*z for j,z in enumerate(d)) % 63
            label = sum(abs(d[j]) << k for k,j in enumerate(positions))
            self.assertEqual(code, label % 63)
            groups[code].append(i)
        self.assertEqual(len(groups), 63)
        self.assertEqual(groups[0], [I,J])
        self.assertTrue(all(len(groups[k]) == 1 for k in range(1,63)))
        for j in positions:
            self.assertNotEqual(WORDS[I][j], WORDS[J][j])

    def test_moment_filter_independently(self):
        def moments(i):
            return tuple(sum(z*j**k for j,z in enumerate(WORDS[i])) for k in range(4))
        self.assertEqual(len({moments(i)[:3] for i in FLAG}), 63)
        self.assertEqual(len({moments(i) for i in FLAG}), 64)
        self.assertEqual(tuple((a-b)//2 for a,b in zip(moments(I),moments(J))), (0,0,0,-36))

    def test_opposite_phases(self):
        for q, ent, success in [(5000,0,66654),(10000,17321,75256),
                                (20000,15492,73844),(40000,0,67570)]:
            a,b,c,d = certify(q,phase=True)
            if ent:
                self.assertTrue(Q(ent,100000) < a <= b < Q(ent+1,100000))
            else:
                self.assertEqual((a,b),(0,0))
            self.assertTrue(Q(success,100000) < c <= d < Q(success+1,100000))
