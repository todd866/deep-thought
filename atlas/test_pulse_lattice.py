"""A finite certificate for the protected clock on a simple cubic lattice."""
from collections import defaultdict
from itertools import product
import unittest

from atlas.test_exchange_pulse import defects, step
from atlas.test_pulse_rigidity import encode

U, V = (0, 0, 0), (1, 0, 0)
BOX = set(product(range(-1, 3), range(-1, 2), range(-1, 2)))
RIM = ((-1, -1), (-1, 0), (-1, 1), (0, 1),
       (1, 1), (1, 0), (1, -1), (0, -1))


def links(vertices):
    """All unordered nearest-neighbour edges touching the given set."""
    for p in vertices:
        for axis, sign in product(range(3), (-1, 1)):
            q = tuple(x + sign * (i == axis) for i, x in enumerate(p))
            yield tuple(sorted((p, q)))


def patch():
    # Unspecified incident edges take either quiet tag. Only the edges
    # affecting the two sensors and the internal wall supports are fixed.
    tags = {}

    def put(a, b, label):
        key = tuple(sorted((a, b)))
        assert key not in tags
        tags[key] = label

    for face, back, phase, contact in ((0, -1, 'B', 'B'), (1, 2, 'A', 'S')):
        for j, p in enumerate(RIM):
            q = RIM[(j + 1) % 8]
            for x in (face, back):
                put((x, *p), (x, *q), 'SD'[j % 2])
            put((face, *p), (back, *p), phase)
        for p, label in zip(RIM[1::2], (phase, 'S', 'D', 'D')):
            put((back, 0, 0), (back, *p), label)
            put((face, 0, 0), (face, *p), contact)
        put((face, 0, 0), (back, 0, 0), contact)
    put(U, V, 'D')
    return tags


class CubicClockTests(unittest.TestCase):
    def test_certificate(self):
        tags = patch()
        edges = set(links(BOX))
        self.assertEqual((len(BOX), len(edges), len(tags)), (36, 141, 67))
        self.assertLessEqual(tags.keys(), edges)
        incident = defaultdict(set)
        for a, b in edges:
            incident[a].add(b)
            incident[b].add(a)
        for sensor, other, side, contact in ((U, V, -1, 'B'), (V, U, 1, 'S')):
            wall = {p for p in BOX if side * (p[0] - sensor[0]) >= 0} - {sensor}
            self.assertEqual(len(wall), 17)
            self.assertEqual(len(incident[sensor]), 6)
            self.assertIn(other, incident[sensor])
            self.assertLessEqual(incident[sensor] - {other}, wall)
            for q in incident[sensor] - {other}:
                self.assertEqual(tags[tuple(sorted((sensor, q)))], contact)
            for p in wall:
                supports = {tags[tuple(sorted((p, q)))] for q in incident[p] & wall}
                self.assertEqual(supports, set('BSD' if sensor == U else 'ASD'))
        self.assertEqual(tags[U, V], 'D')

    def test_original_permutation_with_exterior(self):
        # Include an extra shell of moving sites beyond the certificate.
        vertices = {p for e in links(BOX) for p in e}
        edges = tuple(sorted(set(links(vertices))))
        tags = patch()
        for quiet, outside in product('SD', 'ABSD'):
            word = ''.join(tags.get((p, q), quiet if p in BOX or q in BOX else outside)
                           for p, q in edges)
            pair = (tuple(None if t == 'A' else 0 for t in word),
                    tuple(None if t == 'B' else int(t == 'D') for t in word))
            self.assertEqual(encode(pair), word)
            self.assertFalse(defects(edges, pair[0]) & defects(edges, pair[1]))
            for t in range(36):
                on = defects(edges, pair[1])
                self.assertEqual((U in on, V in on), (t % 6 == 0, t % 6 == 1))
                self.assertEqual(on & (BOX - {U, V}),
                                 {p for p in BOX - {U, V} if (p[0] >= 1) == (t % 2)})
                pair = step(edges, *pair)
