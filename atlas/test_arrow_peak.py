"""Integer checks of cyclic laws, equality and near-equality."""
from collections import Counter
from itertools import product
import unittest


def clips(w):
    return Counter(''.join(w[(i+j)%len(w)] for j in range(4)) for i in range(len(w)))


class Peak(unittest.TestCase):
    def test_cyclic(self):
        good = set(clips('110100'))
        for n in range(1, 14):
            for bits in product('01', repeat=n):
                w = ''.join(bits)
                c = clips(w)
                delta = c['1101']-c['1011']
                self.assertLessEqual(3*abs(delta), min(w.count('1'), w.count('0')))
                full = sum(abs(c[k]-c[k[::-1]]) for k in set(c) | {k[::-1] for k in c})
                self.assertEqual(full, 8*abs(delta))
                if delta < 0:
                    w = w[::-1]
                    c = clips(w)
                bad = sum(v for k,v in c.items() if k not in good)
                self.assertLessEqual(bad, 2*(n-6*abs(delta)))
                if n == 6*abs(delta):
                    self.assertEqual(n%6,0)
                    self.assertIn(w, '110100'*(n//6+1))

    def test_sharp_stability(self):
        for n in range(1, 20):
            c = clips('110100'*n+'0')
            self.assertEqual(sum(v for k,v in c.items() if k not in clips('110100')), 2)
            self.assertEqual(c['1101']-c['1011'], n)


if __name__ == '__main__':
    unittest.main()
