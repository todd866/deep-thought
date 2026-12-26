"""Compare exact bit histograms, with the reference enumerated by word choices."""
from collections import Counter
from itertools import product
import unittest

WORDS = ('01011100010', '011011100010')


def orbit(k):
    # Euler tour on suffixes of k-1 choices.
    remaining = {v: ['1', '0'] for v in map(''.join, product('01', repeat=k-1))}
    stack, out = [('0'*(k-1), '')], []
    while stack:
        v, label = stack[-1]
        if remaining[v]:
            b = remaining[v].pop()
            stack.append(((v+b)[1:], b))
        else:
            out.append(label)
            stack.pop()
    return ''.join(WORDS[int(b)] for b in reversed(out) if b)


def cyclic(s, n):
    extended = s*(2+n//len(s))
    return Counter(extended[i:i+n] for i in range(len(s)))


def reference(k, n):
    counts = Counter()
    for t in product(WORDS, repeat=k+2):
        s = ''.join(t)
        for i in range(len(t[0])):
            assert len(s)-i >= n
            counts[s[i:i+n]] += 1
    return counts


class Period(unittest.TestCase):
    def test_equal_and_sharp(self):
        for k in range(1, 11):
            s = orbit(k)
            self.assertEqual(len(s), 23*2**(k-1))
            n = 11*k+2
            hist = cyclic(s, n)
            self.assertEqual(reference(k, n), Counter({w: 4*c for w,c in hist.items()}))
            if k >= 2:
                self.assertEqual(cyclic(s, n-10)[WORDS[0]*(k-1)+"010"], 1)
            witness = WORDS[0]*k+'010'
            law = reference(k, n+1)
            self.assertEqual(law[witness], 2)
            self.assertNotEqual(4*cyclic(s, n+1)[witness], law[witness])

    def test_base(self):
        self.assertEqual(orbit(1).count('1'), 11)
        self.assertEqual(len(orbit(1)), 23)


if __name__ == '__main__':
    unittest.main()
