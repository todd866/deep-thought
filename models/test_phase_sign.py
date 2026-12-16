"""Compare field certificates with exhaustive waivers and physical replay."""
from itertools import product
import unittest

if __package__:
    from .phase_sign import LIFTS, SUM, classify, physical, signs, words
else:
    from phase_sign import LIFTS, SUM, classify, physical, signs, words


def performance(rule, seed, n):
    """Direct physical control in integer units of 1/(21n) turn."""
    q = 21*n
    x = [0, 0, 6, 18]
    y = [a*7*n for a in seed]
    ok = 0
    for i in range(9):
        target = sum(a*b for a, b in zip(rule, y)) % q
        free = sum(a*b for a, b in zip(rule, x)) % q
        def distance(z):
            return min((z-target)%q, (target-z)%q)
        value = min(((free+21*j)%q for j in range(n)), key=distance)
        x, y = x[1:]+[value], y[1:]+[target]
        if distance(value) <= 7:
            ok |= 1 << i
    return ok


class SignTests(unittest.TestCase):
    def test_reversal(self):
        refs = words(SUM)
        backward = words((1, 2, 2, 2))
        self.assertEqual(set(backward), {x[::-1] for x in refs})
        self.assertEqual(signs(refs), (2, 2, 0, 2, 2, 1, 2, 2, 2))
        self.assertEqual(signs(backward), signs(refs)[::-1])
        self.assertEqual(classify(SUM), ({3}, {3}, 16, 4))
        self.assertEqual(classify((1, 2, 2, 2)), ({7}, {7}, 16, 4))

    def test_constant_preserving_rules(self):
        failures = []
        count = 0
        for rule in product(range(3), repeat=4):
            if rule[0] and sum(rule)%3 == 1:
                count += 1
                zero, exceptional, _, _ = classify(rule)
                self.assertTrue(exceptional <= zero)
                if exceptional != zero:
                    failures.append(rule)
        self.assertEqual(count, 18)
        self.assertEqual(failures, [(2, 2, 1, 2)])
        self.assertEqual(classify(failures[0]), ({1, 9}, set(), 8, 8))

    def test_same_code(self):
        for rule in LIFTS:
            self.assertEqual(words(rule), words(SUM))
        self.assertEqual([physical(r)[1] for r in LIFTS],
                         [(1, 2, 4, 5, 6, 7, 8, 9), tuple(range(1, 10)), None])

    def test_all_faces_by_physical_replay(self):
        for n in (1, 2, 5, 8):
            for rule, missing in zip(LIFTS, [{507, 511}, {511}, set()]):
                attainable = [performance(rule, seed, n)
                              for seed in product(range(3), repeat=4)]
                failed = {m for m in range(512) if all(m & a != m for a in attainable)}
                self.assertEqual(failed, missing)
