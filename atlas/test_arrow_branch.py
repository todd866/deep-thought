"""Exact checks for five-bit rigidity and six-bit message transmission."""
from itertools import product
from unittest import TestCase, main


def words(n):
    return (''.join(bits) for bits in product('01', repeat=n))


def clips(w, k):
    return {w[i:i+k] for i in range(len(w)-k+1)}


def circular(w, k):
    return clips(w+w[:k-1], k)


def legal(s):
    return not s.intersection(x[::-1] for x in s)


def path(message):
    return '01100'+''.join('0'*int(b)+'101100' for b in message)


class Branch(TestCase):
    def test_local(self):
        for w in words(11):
            if all(v != v[::-1] for k in (5,6) for v in clips(w,k)):
                self.assertEqual(w[2],w[8])

    def test_stationary(self):
        sets = {frozenset(circular(w,5)) for w in words(6) if legal(circular(w,5))}
        clock = '110100'
        self.assertEqual(sets, {frozenset(circular(w,5)) for w in (clock,clock[::-1])})
        self.assertFalse(legal(set.union(*map(set,sets))))

    def test_messages(self):
        allowed = clips(path('01'),6)
        self.assertEqual(len(allowed),10)
        self.assertTrue(legal(allowed))
        for w in words(9):
            s = path(w)
            self.assertLessEqual(clips(s,6),allowed)
            read = ''.join(str(int(s[i+5]=='0')) for i in range(len(s)-5) if s[i:i+5]=='01100')
            self.assertEqual(read,w)


if __name__ == '__main__':
    main()
