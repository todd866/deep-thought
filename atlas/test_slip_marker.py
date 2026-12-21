"""Forward marker traversal using the current local timer readings."""
from itertools import product
import random
import unittest
from atlas.test_slip_trim import advance, adjust, bad, run


def length(z, block, rev):
    _, counter, bits = z
    left = bits[block-1] if block else counter % 2
    return 3 if left == bits[block] else (2 if rev else 4)


def drive(base, bits, rev):
    z = base, 1+rev, tuple(b ^ rev for b in bits)
    memory = [0]*(3*len(bits))
    block = pos = 0
    out = []
    while block < len(bits):
        size = length(z, block, rev)
        sites = [3*block+j for j, s in enumerate((0, size-2, size-1), 1) if pos == s]
        for j in sites:
            memory[j-1] ^= bad(z[0][j], rev)
        if rev:
            z = advance(*adjust(z, memory, sites, 1), inverse=True)
        else:
            z = adjust(advance(*z), memory, sites, 1)
        out.append(z[0][-1])
        pos += 1
        if pos == size:
            block += 1
            pos = 0
    out.append(advance(*z, inverse=rev)[0][-1])
    return out, tuple(memory)


class Marker(unittest.TestCase):
    def test_clock_patterns(self):
        rng = random.Random(783)
        for m in range(8):
            for bits in product((0, 1), repeat=m):
                for rev in (False, True):
                    x = tuple(rng.randrange(14) for _ in range(3*m+2))
                    self.assertEqual(drive(x, bits, rev), run(x, bits, rev))

    def test_long_chain(self):
        rng = random.Random(908)
        tail = tuple(rng.randrange(14) for _ in range(301))
        for rev in (False, True):
            a, ma = drive((2,)+tail, (0, 1)*50, rev)
            b, mb = drive((0,)+tail, (0, 1)*50, rev)
            self.assertEqual((a[:-1], ma), (b[:-1], mb))
            self.assertNotEqual(a[-1], b[-1])
            self.assertEqual(len(a), 201 if rev else 401)
