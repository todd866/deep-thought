"""Test local reversible scans and repeated feedback including failure cases."""
import unittest
from itertools import product


def scan(q, x, r=0, sign=1):
    for v in x:
        r = (r+sign*v) % q
    return r


def drive(q, x, r):
    # Rotate and displace a pair in opposite directions.
    return ((x[-1]+r) % q, (x[0]-r) % q, *x[1:-1])


class RecordReuse(unittest.TestCase):
    def test_replay(self):
        for n,q in product(range(2,6), (2,3,4)):
            seen = set()
            for x in product(range(q), repeat=n):
                r = scan(q,x)
                cached = fresh = x
                for _ in range(11):
                    cached = drive(q,cached,r)
                    fresh = drive(q,fresh,scan(q,fresh))
                    self.assertEqual(cached,fresh)
                    self.assertEqual(scan(q,cached,r,-1),0)
                seen.add(cached)
            self.assertEqual(len(seen),q**n)

    def test_cleanup(self):
        for q in (2,3,4):
            for x,y in product(product(range(q),repeat=3),repeat=2):
                self.assertEqual(scan(q,y,scan(q,x),-1),(sum(x)-sum(y)) % q)

    def test_endpoint_agreement_is_too_weak(self):
        # A bit flipped twice returns to its start. A command between flips
        # can distinguish the two histories despite perfect final cleanup.
        x = (0,0,0)
        y = (1,0,0)
        self.assertNotEqual(drive(2,y,scan(2,x)),drive(2,y,scan(2,y)))
        self.assertEqual(scan(2,x,scan(2,x),-1),0)

    def test_extra_memory(self):
        # A larger register stores both parity and the first bit. Both
        # operations are reversible. Equal parity need not clear the register.
        def load(x):
            return (scan(2,x),x[0])
        x,y = (0,0),(1,1)
        self.assertEqual(load(x)[0],load(y)[0])
        self.assertNotEqual(load(x),load(y))
