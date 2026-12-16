"""Compare the classical clue protocol to the independent projector model."""
from fractions import Fraction as F
from itertools import product
from math import log2
import unittest

if __package__:
    from . import square_advice as clue, square_record as quantum
else:
    import square_advice as clue, square_record as quantum


class AdviceTests(unittest.TestCase):
    def test_ideal_law(self):
        for i,j in product(range(3), repeat=2):
            ideal = quantum.joint((0,0,0,0),i,j)
            for labels in (2,3):
                self.assertEqual(dict(clue.joint(1,i,j,labels)),ideal)

    def test_all_output_probabilities(self):
        for score,labels in product((F(8,9),F(983,1000),F(99,100)),(2,3)):
            for i,j in product(range(3),repeat=2):
                law = clue.joint(score,i,j,labels)
                self.assertEqual(sum(law.values()),1)
                for a,b in product(quantum.ROWS[i],quantum.COLS[j]):
                    self.assertEqual(law[a,b],(score if a[j]==b[i] else 1-score)/8)

    def test_message_independent_of_visible_transcript(self):
        for score,labels,i,j in product((F(8,9),F(983,1000),1),(2,3),range(3),range(3)):
            law = clue.joint(score,i,j,labels)
            full = clue.transcript(score,i,j,labels)
            for m in range(labels):
                for (a,b),p in law.items():
                    self.assertEqual(full[m,a,b],p/labels)

    def test_replace_message(self):
        for labels,i,j in product((2,3),range(3),range(3)):
            replaced = clue.transcript(1,i,j,labels,replace=True)
            self.assertEqual(replaced,clue.transcript(F(8,9),i,j,labels))
            self.assertEqual(sum(p for (_,a,b),p in replaced.items() if a[j]==b[i]),F(8,9))

    def test_posterior_bound(self):
        for labels in (2,3):
            for n in range(101):
                score = F(8,9)+F(n,900)
                rows = clue.channel(score,labels)
                self.assertTrue(all(sum(row)==1 for row in rows))
                self.assertEqual(1-sum(map(min,zip(*rows)))/9,score)
            self.assertAlmostEqual(clue.information(clue.channel(F(8,9),labels)),0)
            self.assertAlmostEqual(clue.information(clue.channel(1,labels)),
                                   2/3 if labels==2 else log2(1.5))

    def test_information_at_reported_score(self):
        for labels,bits in ((2,0.40684998182412163),(3,0.3453327073926482)):
            self.assertAlmostEqual(clue.information(clue.channel(F(983,1000),labels)),bits)
        for score in (F(7,9),F(11,10)):
            with self.assertRaises(ValueError):
                clue.channel(score)
