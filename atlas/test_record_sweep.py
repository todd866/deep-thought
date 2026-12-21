"""Verify local reversible sweep writing a target into an alternating sum."""
from collections import Counter
from itertools import combinations, product
import unittest


def alt_sum(cells, n):
    return (sum(cells[::2]) - sum(cells[1::2])) % n


def sweep(state, n):
    s = list(state)
    s[0], s[1] = s[1], s[0]
    for i in range(1, len(s) - 1):
        s[i], s[i + 1] = s[i + 1], (s[i + 1] - s[i]) % n
    return tuple(s)


def inv_sweep(state, n):
    s = list(state)
    for i in range(len(s) - 2, 0, -1):
        s[i], s[i + 1] = (s[i] - s[i + 1]) % n, s[i]
    s[0], s[1] = s[1], s[0]
    return tuple(s)


def pair_shift(cells, i, j, g, n):
    return tuple((v + (g if k in (i, j) else 0)) % n for k, v in enumerate(cells))


class RecordSweep(unittest.TestCase):
    def test_sweep_properties(self):
        for d, n in product(range(1, 5), (2, 3, 4)):
            pairs = [(i, j) for i, j in combinations(range(d), 2) if (j - i) % 2]
            for target in range(n):
                joint, residual, network = Counter(), Counter(), Counter()
                for cells in product(range(n), repeat=d):
                    state = (target,) + cells
                    out = sweep(state, n)
                    self.assertEqual(inv_sweep(out, n), state)
                    self.assertEqual(sweep(inv_sweep(state, n), n), state)
                    res, net = out[0], out[1:]
                    self.assertEqual(alt_sum(net, n), target)
                    joint[res, net] += 1
                    residual[res] += 1
                    network[net] += 1
                self.assertEqual((len(residual), set(residual.values())), (n, {n ** (d - 1)}))
                self.assertEqual((len(network), set(network.values())), (n ** (d - 1), {n}))
                self.assertEqual(len(joint), n ** d)
                self.assertTrue(all(joint[r, net] * (n ** d) == residual[r] * c
                                    for r in range(n) for net, c in network.items()))
                for k in range(d):
                    for idx in combinations(range(d), k):
                        marg = Counter()
                        for net, c in network.items():
                            marg[tuple(net[m] for m in idx)] += c
                        self.assertEqual((len(marg), set(marg.values())), (n ** k, {n ** (d - k)}))
                for (i, j), g in product(pairs, range(n)):
                    shifted = Counter()
                    for (r, net), c in joint.items():
                        snet = pair_shift(net, i, j, g, n)
                        self.assertEqual(alt_sum(snet, n), target)
                        shifted[r, snet] += c
                    self.assertEqual(shifted, joint)


class EarlyReadout(unittest.TestCase):
    def test_every_two_round_binary_writer_on_three_cells(self):
        from itertools import permutations, product
        # A layer may act on both outer links or the middle link.
        # Include every pair permutation, including the identity.
        states = list(product(range(2), repeat=4))
        gates = list(permutations(range(4)))
        def layer(left, right, middle):
            def run(x):
                a, b, c, d = x
                a, b = divmod(left[2*a+b], 2)
                c, d = divmod(right[2*c+d], 2)
                b, c = divmod(middle[2*b+c], 2)
                return 8*a + 4*b + 2*c + d
            return tuple(map(run, states))
        identity = tuple(range(4))
        layers = {layer(g, h, identity) for g in gates for h in gates}
        layers.update(layer(tuple(x ^ a for x in identity),
                            tuple(x ^ b for x in identity), g)
                      for a, b, g in product((0, 2), (0, 1), gates))
        starts = {tuple(sorted(p[:8])) for p in layers}
        codes = {tuple((y & 7).bit_count() % 2 for y in p) for p in layers}
        for support, code in product(starts, codes):
            self.assertEqual(sum(code[i] for i in support), 4)
