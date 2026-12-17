from fractions import Fraction as F
from itertools import product
from math import log2,sqrt
from unittest import TestCase

from models.square_cue import EXCLUDE,PRIVATE,PLANAR,IDEAL,ceiling,information,layers


class CueTest(TestCase):
    def test_channels(self):
        rows = [(F(i,4),F(j,4),F(4-i-j,4)) for i in range(5) for j in range(5-i)]
        for channel in product(rows,repeat=3):
            a,stars,c,pre,post = layers(channel)
            b = sum(stars)
            self.assertEqual(a+b+c,1)
            self.assertEqual(pre,a/3+b/2+c)
            self.assertEqual(post,a/2+3*b/4+c)
            loss = a+3*min(stars)/2
            self.assertGreaterEqual(loss,2-3*pre)
            self.assertGreaterEqual(loss,F(5,2)-3*post)
            self.assertGreaterEqual(a,3-6*pre)
            self.assertGreaterEqual(a,3-4*post)

    def test_advice(self):
        self.assertEqual(layers(EXCLUDE)[3:],(F(1,2),F(3,4)))
        self.assertEqual(layers(PRIVATE)[3:],(F(2,3),F(5,6)))
        self.assertAlmostEqual(information(EXCLUDE),log2(1.5))
        self.assertAlmostEqual(information(PRIVATE),2/3)
        self.assertAlmostEqual(ceiling(F(3,4)),IDEAL)
        self.assertLess(ceiling(F(3,4),private=True),IDEAL)
        self.assertAlmostEqual(ceiling(F(5,6),private=True),IDEAL)
        self.assertAlmostEqual(ceiling(F(1,3),index=False),PLANAR)

    def test_private_axes(self):
        # Fixed Alice directions for each endpoint of each pair, by pair.
        frames = ((0,1,1),(0,1,0))
        pairs = ((0,1),(0,2),(1,2))
        for e,(i,j) in enumerate(pairs):
            options = {(frames[y][i],frames[y][j]) for y in range(2) if PRIVATE[e][y]}
            self.assertEqual(len(options),1)
            u,v = options.pop()
            self.assertNotEqual(u,v)
            for sign in (-1,1):
                alice = tuple(((k==u)+sign*(k==v))/sqrt(2) for k in range(2))
                self.assertAlmostEqual(.5+(alice[u]+sign*alice[v])/4,IDEAL)
