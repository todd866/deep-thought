"""In-place cue gates on the full timer permutation, including undo."""
from itertools import product
import random
import unittest
from atlas.test_slip_relays import advance
from atlas.test_slip_duplex import PREP


def bad(p, rev):
    return ((p+7) % 14 in PREP) == ((p+(-1 if rev else 1)) % 14 in PREP)


def adjust(z, memory, sites, sign):
    x = list(z[0])
    for j in sites:
        x[j] = (x[j]+sign*2*memory[j-1]) % 14
    return (tuple(x), *z[1:])


def run(base, bits, rev):
    n = len(base)
    initial = base, 1+rev, tuple(b ^ rev for b in bits)
    z = initial
    memory = [0]*(n-2)
    faults = 0
    cues = {}
    for j in range(1, n):
        if j % 3 == 2:
            i = (j-2)//3
            faults += bits[i] != (bits[i-1] if i else 1)
        arrival = j-faults if rev else j+faults
        if j < n-1:
            cues.setdefault(arrival, []).append(j)
    out = []
    for t in range(1, arrival+1):
        sites = cues.get(t, ())
        for j in sites:
            memory[j-1] ^= bad(z[0][j], rev)
        # Forward neighbours sample old inputs. Inverse neighbours sample
        # restored inputs. Place the translation on the corresponding side.
        if rev:
            z = advance(*adjust(z, memory, sites, 1), inverse=True)
        else:
            z = adjust(advance(*z), memory, sites, 1)
        out.append(z[0][-1])
    flags = tuple(memory)
    for t in range(arrival, 0, -1):
        sites = cues.get(t, ())
        if rev:
            z = adjust(advance(*z), memory, sites, -1)
        else:
            z = advance(*adjust(z, memory, sites, -1), inverse=True)
        for j in sites:
            memory[j-1] ^= bad(z[0][j], rev)
    assert z == initial and not any(memory)
    return out, flags


class Trim(unittest.TestCase):
    def compare(self, tail, bits, rev):
        a, ma = run((2,)+tail, bits, rev)
        b, mb = run((0,)+tail, bits, rev)
        self.assertEqual(a[:-1], b[:-1])
        self.assertNotEqual(a[-1], b[-1])
        self.assertEqual(ma, mb)

    def test_every_five_site_tail(self):
        for rev, bit in product((False, True), (0, 1)):
            for tail in product(range(14), repeat=4):
                self.compare(tail, (bit,), rev)

    def test_three_hundred_gates(self):
        rng = random.Random(44)
        for rev in (False, True):
            for bits in ((0, 1)*50, (1,)*100, tuple(rng.randrange(2) for _ in range(100))):
                self.compare(tuple(rng.randrange(14) for _ in range(301)), bits, rev)
