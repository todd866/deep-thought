from itertools import combinations
from random import Random
import unittest
from triangle_learning import certificate, learn, repair


class TriangleLearning(unittest.TestCase):
    def setUp(self):
        rng = Random(712)
        self.edges = list(combinations(range(8), 2))
        rng.shuffle(self.edges)
        self.offset = rng.getrandbits(28)
        self.columns = [0]*28
        for t in range(1024):
            word = self.emit(rng.getrandbits(8))
            for j in range(28):
                self.columns[j] |= (((word >> j) & 1) ^ (rng.randrange(10) == 0)) << t
        self.checks = learn(self.columns, 1024)

    def emit(self, x):
        return self.offset ^ sum((((x >> a) ^ (x >> b)) & 1) << j
                                 for j, (a, b) in enumerate(self.edges))

    def test_identification(self):
        truth = {}
        for tri in combinations(range(28), 3):
            if len({v for i in tri for v in self.edges[i]}) == 3:
                truth[tri] = sum(self.offset >> i & 1 for i in tri) % 2
        self.assertEqual(len(truth), 56)
        self.assertEqual(self.checks, truth)
        self.assertEqual(len(learn([0]*28, 1024)), 3276)

    def test_repair(self):
        clean = self.emit(137)
        for weight in range(4):
            for indices in combinations(range(28), weight):
                corrupted = clean ^ sum(1 << j for j in indices)
                self.assertEqual(repair(corrupted, 28, self.checks), clean)
        other = self.emit(136)
        self.assertEqual((clean ^ other).bit_count(), 7)
        self.assertEqual(repair(other, 28, self.checks), other)

    def test_hole(self):
        ring = [(i, (i+1) % 4) for i in range(4)]
        edges = ring + [(v, i+4) for i, pair in enumerate(ring) for v in pair]
        columns = [sum((((x >> a) ^ (x >> b)) & 1) << x for x in range(256))
                   for a, b in edges]
        before = learn(columns, 256)
        self.assertEqual(len(before), 4)
        for j in (0, 4):
            columns[j] ^= (1 << 256)-1
        self.assertEqual(learn(columns, 256), before)
        self.assertEqual(columns[0] ^ columns[1] ^ columns[2] ^ columns[3], (1 << 256)-1)

    def test_certificates(self):
        triples = [(i, 4+2*i, 5+2*i) for i in range(4)]
        masks = [sum(1 << i for i in tri) for tri in triples]
        identified = 0
        for target in range(4096):
            known, witness = certificate(triples, target)
            if known:
                identified += 1
                result = 0
                for i, m in enumerate(masks):
                    if witness >> i & 1:
                        result ^= m
                self.assertEqual(result, target)
            else:
                self.assertTrue(all((m & witness).bit_count() % 2 == 0 for m in masks))
                self.assertEqual((target & witness).bit_count() % 2, 1)
        self.assertEqual(identified, 16)
        self.assertFalse(certificate(triples, 15)[0])
        self.assertTrue(certificate(triples + [(0, 1, 12), (2, 3, 12)], 15)[0])
