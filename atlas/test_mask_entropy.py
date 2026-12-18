from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil
import unittest
from atlas.late_query import fractions, run, retention, schedule
from atlas.mask_entropy import minimisers, realise
from atlas.reset_ledger import entropy


class Masks(unittest.TestCase):
    def test_equal_and_half(self):
        for d in (2,3):
            self.assertEqual(minimisers([F(2,5)]*d),
                             [{(0,)*d:F(3,5),(1,)*d:F(2,5)}])
            self.assertEqual(len(minimisers([F(1,2)]*d)),2**(d-1))

    def test_distinct_optima(self):
        law = minimisers([F(i,5) for i in (1,2,4)])
        self.assertEqual(len(law),2)
        self.assertEqual({p.get((1,1,1),0) for p in law},{0,F(1,5)})
        for p in law:
            self.assertAlmostEqual(entropy(p.values()),1.3709505944546687)
            for m in (10,1000):
                targets, _ = fractions(m, realise(m,p))
                for a,b in zip(targets,(.2,.4,.8)):
                    self.assertGreaterEqual(a,b)

    def test_cross_round_information(self):
        for masks in (((1,1),(1,0),(0,1)), ((0,0),(1,1),(1,1))):
            joint, old, new = Counter(), Counter(), Counter()
            for word in product(range(3), repeat=6):
                rows = list(zip(word[::2],word[1::2]))
                a,b = run(masks,rows[:2]),run(masks,rows)
                old[a] += 1
                new[b] += 1
                joint[a,b] += 1
            def h(counts):
                return entropy(k/sum(counts.values()) for k in counts.values())
            self.assertAlmostEqual(h(old)+h(new)-h(joint),h(Counter(masks)))

    def test_no_joint_repairs(self):
        # Replace 001 by 101 or 011 and 110 by 101 to keep 111 absent.
        for m in (1000,10000,100000):
            w = len(schedule(m,(.2,.4,.8)))
            a,b,c = [ceil(w*t/retention(w)**m) for t in (.2,.4,.8)]
            counts = {(1,1,0):w-c, (1,0,1):a+c-w,
                      (0,1,1):b+c-w, (0,0,1):2*w-a-b-c}
            self.assertGreaterEqual(min(counts.values()),0)
            rows = tuple(Counter(counts).elements())
            achieved, joint = fractions(m, rows)
            self.assertEqual(joint,0)
            for x,y in zip(achieved,(.2,.4,.8)):
                self.assertGreaterEqual(x,y)
