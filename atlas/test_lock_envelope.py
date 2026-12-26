"""Exact cyclic counts for the two extremal stationary extensions."""
from collections import Counter
from itertools import product
import unittest


def hist(s, n):
    w = s*(1+(n-1+len(s)-1)//len(s))
    return Counter(w[i:i+n] for i in range(len(s)))


def extremes(s, n):
    # Rotate to start on zero and identify visits to the all-ones vertex.
    i = s.index('0')
    gaps = (s[i:]+s[:i]).split('0')[1:]
    lengths = [min(n-1, len(g)) for g in gaps]
    a = len(s)-len(gaps)-sum(lengths)
    b = lengths.count(n-1)
    compact = ''.join('0'+'1'*j for j in lengths)
    m, rem = divmod(a, b) if b else (0, 0)
    for i, j in enumerate(lengths):
        if j == n-1:
            lengths[i] += m + int(rem > 0)
            rem -= int(rem > 0)
    balanced = ''.join('0'+'1'*j for j in lengths)
    return balanced, compact, a, b


class Envelope(unittest.TestCase):
    def test_all_cycles(self):
        for size in range(1, 10):
            for bits in product('01', repeat=size):
                s = ''.join(bits)
                if '0' not in s:
                    continue
                for n in range(2, 8):
                    low, base, a, b = extremes(s, n)
                    law = hist(s, n)
                    self.assertEqual((a, b), (law['1'*n], law['0'+'1'*(n-1)]))
                    self.assertEqual(hist(low, n), law)
                    self.assertEqual(hist(base, n)+Counter({'1'*n: a}), law)
                    for j in (1, 2, 5, 10):
                        self.assertEqual(hist(low, n+j)['1'*(n+j)], max(0, a-j*b))
                        self.assertEqual(hist(base, n+j)['1'*(n+j)], 0)

    def test_common_law(self):
        s = '0111111011'
        other = '0111101111'
        self.assertEqual(hist(s, 3), hist(other, 3))
        self.assertEqual(extremes(s, 3), (other, '011011', 4, 2))
        self.assertEqual(hist(s, 5)['11111'], 2)
        self.assertEqual(hist(other, 5)['11111'], 0)


if __name__ == '__main__':
    unittest.main()
