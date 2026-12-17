"""Enumerate the classical mixtures and overlap after a coherent export."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest


def profiles():
    for values in product(range(3), repeat=7):
        d = (0,) + values
        if all(d[s] <= d[s | bit] for s in range(8) for bit in (1, 2, 4)):
            yield d


def preparations(d):
    for level, mask in product((1, 2), (0, 1)):
        groups = [s for s in range(1, 8) if d[s] >= level and
                  all(d[s ^ bit] < level for bit in (1, 2, 4) if s & bit)]
        options = [[v for v in range(8) if v & s == v and v.bit_count() % 2 == mask]
                   for s in groups]
        choices = list(product(*options))
        for strings in choices:
            yield level, mask, list(zip(groups, strings)), F(1, 4*len(choices))


class ReaderTest(unittest.TestCase):
    def test_profiles(self):
        count = 0
        for d in profiles():
            count += 1
            rows = list(preparations(d))
            for coalition in range(8):
                laws = [Counter(), Counter()]
                echo = F(0)
                for level, mask, shares, weight in rows:
                    local = tuple((g, v & coalition) for g, v in shares if g & coalition)
                    outputs = []
                    for b in (0, 1):
                        target = mask ^ b
                        view = (level, target, local) if coalition else ()
                        laws[b][view] += weight
                        outputs.append(next((target ^ (v.bit_count() % 2)
                                             for g, v in local if g & coalition == g), 0))
                    echo += weight * (outputs[0] == outputs[1])
                self.assertEqual([sum(law.values()) for law in laws], [1, 1])
                tv = sum((laws[0] - laws[1]).values())
                self.assertEqual(tv, F(d[coalition], 2))
                self.assertEqual((7 + 2*echo)/9, 1 - 2*tv/9)
        self.assertEqual(count, 148)

    def test_all_target_masks(self):
        for initial in range(8):
            for flips in range(8):
                # X-basis amplitudes scaled by sqrt(8).
                def sign(s, v):
                    return (-1)**((s & v).bit_count())
                def overlap(delta):
                    return sum(sign(s, initial)*sign(s, initial ^ delta)
                               for s in range(8))
                self.assertEqual(overlap(flips), 8 * (flips == 0))
                self.assertEqual(overlap(flips ^ flips), 8)
