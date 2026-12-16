"""Exact repeated-message tests with and without reference refresh."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .square_reuse import rotation_law, pad_law, padded_answers, tv
    from .square_record import joint
else:
    from square_reuse import rotation_law, pad_law, padded_answers, tv
    from square_record import joint


class ReuseTests(unittest.TestCase):
    def test_all_binary_reply_tables(self):
        # Each column has odd parity. A row is possible only if Bob's
        # three entries can be matched by a legal even Alice line.
        columns = [v for v in product((0,1),repeat=3) if sum(v)%2]
        supports = []
        for table in product(columns,repeat=3):
            possible = {i for i,row in enumerate(zip(*table)) if sum(row)%2 == 0}
            self.assertLessEqual(len(possible),2)
            supports.append(possible)
        self.assertEqual(len(supports),64)
        count = 0
        for left,right in product(supports,repeat=2):
            if len(left|right) == 3:
                self.assertTrue(left-right)
                self.assertTrue(right-left)
                count += 1
        self.assertEqual(count,1536)

    def test_two_rounds(self):
        for score in (1,F(983,1000),F(8,9)):
            d = 9*score-8
            for i,j in product(range(3),repeat=2):
                law = rotation_law((i,j),score)
                same = law[0,0]+law[1,1]
                self.assertEqual(same,F(1,2)+d*d*(F(1,3) if i==j else -F(1,6)))
                self.assertEqual(law[0,0]+law[0,1],F(1,2))

    def test_uniform_pad(self):
        for n in range(1,5):
            keys = dict.fromkeys(product((0,1),repeat=n),F(1,2**n))
            for rows in product(range(3),repeat=n):
                self.assertEqual(pad_law(rows,keys),keys)

    def test_reused_bit(self):
        for n in range(2,9):
            keys = {(0,)*n:F(1,2),(1,)*n:F(1,2)}
            mixed = pad_law((2,)*n,keys)
            self.assertEqual(tv(pad_law((0,)*n,keys),mixed),1-F(2,2**n))
            self.assertEqual(tv(pad_law((0,)*n,keys),pad_law((1,)+(0,)*(n-1),keys)),1)

    def test_full_answers(self):
        for i,j in product(range(3),repeat=2):
            law = padded_answers(i,j)
            for (a,b),p in joint((0,0,0,0),i,j).items():
                for m in (0,1):
                    self.assertEqual(law[m,a,b],p/2)
            self.assertEqual(sum(law.values()),1)
