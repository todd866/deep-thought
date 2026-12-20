"""Finite cyclic implementation checks, including dirty and exhausted memory."""
from itertools import product
from unittest import TestCase


def swap(x, b):
    return b if x is None else None if x == b else x


def advance(x, m):
    b = x[0]
    if b is not None:
        m = (swap(m[-1], b),) + m[:-1]
    return x[1:]+x[:1], m


def undo(x, m):
    b = x[-1]
    if b is not None:
        m = m[1:] + (swap(m[0], b),)
    return x[-1:]+x[:-1], m


class Registration(TestCase):
    def test_all_states(self):
        tapes = list(product((None,0,1),repeat=4))
        for x,m in product(tapes,repeat=2):
            self.assertEqual(undo(*advance(x,m)),(x,m))
            self.assertEqual(advance(*undo(x,m)),(x,m))

    def test_histories(self):
        for n in range(8):
            seen = set()
            for events in product((None,0,1),repeat=n):
                x,m = events,(None,)*(n+1)
                for _ in events:
                    x,m = advance(x,m)
                k = m.index(None)
                self.assertEqual(m[:k][::-1],tuple(b for b in events if b is not None))
                seen.add(m)
            self.assertEqual(len(seen),2**(n+1)-1)

    def test_overflow(self):
        x,m = (1,), (None,)*4
        for _ in range(8):
            x,m = advance(x,m)
        self.assertEqual(m,(None,)*4)

    def test_dirty_collision(self):
        self.assertEqual(advance((0,), (None,))[1],advance((None,), (0,))[1])
