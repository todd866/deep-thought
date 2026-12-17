from itertools import product
from unittest import TestCase

from models.square_conjugate import corrected, pauli_masks, relative, visible


def partitions(n, prefix=()):
    if n == len(prefix):
        yield prefix
    else:
        for x in range(max(prefix, default=-1) + 2):
            yield from partitions(n, prefix + (x,))


class ConjugateTest(TestCase):
    def test_all_small_partitions(self):
        for n in range(1, 5):
            for a, b in product(partitions(n), repeat=2):
                edges = list(zip(a, b))
                self.assertEqual(set(pauli_masks(edges)),
                                 {m for m in range(1 << n) if visible(edges, m)})

    def test_path(self):
        edges = [(0, 0), (0, 1), (1, 1)]
        self.assertEqual(set(pauli_masks(edges)), {0, 3, 6})
        def signature(bit):
            law = [(a, b, a ^ bit) for a, b in product(range(2), repeat=2)]
            return [sum((-1)**sum(x for i, x in enumerate(row) if m >> i & 1)
                        for row in law) for m in range(8)]
        self.assertEqual([m for m, (x, y) in enumerate(zip(signature(0), signature(1)))
                          if x != y], [5])
        self.assertTrue(visible([(0, 0), (0, 1), (0, 1)], 5))

    def test_decoder(self):
        for n in range(1, 11):
            words = list(product(range(2), repeat=n))
            self.assertEqual({corrected(w)[1] for w in words}, set(words))
            self.assertEqual({(corrected(w)[0], corrected(w)[1][0]) for w in words},
                             {(0, 0), (1, 1)})
            classes = {}
            for w in words:
                classes.setdefault(relative(w), set()).add(w)
            self.assertEqual(len(classes), 2**(n-1))
            for w in words:
                self.assertEqual(classes[relative(w)], {w, tuple(1-x for x in w)})

    def test_unilateral_payoff(self):
        # On endpoints only. Compute <psi|A tensor B|psi> by following
        # each computational basis ket on both sides, including Y phases.
        def act(op, x):
            target, phase = x, 1
            for j, char in enumerate(op):
                sign = (-1)**(x >> j & 1)
                if char in "XY":
                    target ^= 1 << j
                if char == "Y":
                    phase *= 1j * sign
                if char == "Z":
                    phase *= sign
            return target, phase

        def numerator(a, b, s, t):
            amp = (1, 1j*s, 1j*t, -s*t)
            value = 0
            for x in range(4):
                i, v = act(a, x)
                j, w = act(b, x)
                if i == j:
                    value += amp[i].conjugate()*amp[x]*v*w
            return value

        for s, t in product((-1, 1), repeat=2):
            matrix = [[numerator(a, b, s, t) for b in ("IZ", "XX")]
                      for a in ("IZ", "YY")]
            self.assertEqual(matrix, [[4, 0], [0, 4*s*t]])
            for x in range(4):
                def chain(a, b):
                    y, p = act(a, x)
                    z, q = act(b, y)
                    return z, p*q
                y, p = chain("IZ", "YY")
                self.assertEqual(chain("YY", "IZ"), (y, -p))

    def test_rounding_against_fixed_columns(self):
        for row, a, b, left, right in product(range(2), repeat=5):
            def wins(x, y):
                return (x == left) + (y == (right ^ row)) + (x == y)
            self.assertGreaterEqual(wins(a, a), wins(a, b))
