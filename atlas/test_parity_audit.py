from itertools import combinations, product
from random import Random
import unittest
from parity_audit import audit, rows_from_checks
from triangle_learning import learn


def kinds(width):
    """Every signed mask over the given number of coordinates."""
    return [(mask, sign) for mask in range(1 << width) for sign in (0, 1)]


def satisfied(rows, word):
    return all((word & mask).bit_count() % 2 == sign for mask, sign in rows)


def contradiction(rows, subset):
    mask = 0
    sign = 0
    for i in subset:
        mask ^= rows[i][0]
        sign ^= rows[i][1]
    return mask == 0 and sign == 1


def brute(rows, width):
    """Return satisfying words, the kernel size and every inclusion-minimal contradiction."""
    words = [x for x in range(1 << width) if satisfied(rows, x)]
    kernel = sum(satisfied([(mask, 0) for mask, _ in rows], x) for x in range(1 << width))
    found = [s for size in range(1, len(rows)+1)
             for s in combinations(range(len(rows)), size)
             if contradiction(rows, s)]
    sets = list(map(set, found))
    minimal = [s for s, members in zip(found, sets)
               if not any(other < members for other in sets)]
    return words, kernel, minimal


def compare(case, rows):
    width = max((mask.bit_length() for mask, _ in rows), default=0)
    words, kernel, minimal = brute(rows, width)
    result = audit(rows)
    case.assertEqual(result.width, width)
    case.assertEqual(kernel, 1 << (width - result.rank))
    case.assertIs(result.consistent, bool(words))
    case.assertIs(result.consistent, not minimal)
    if result.consistent:
        case.assertIsNone(result.subset)
        case.assertIn(result.word, words)
    else:
        case.assertIsNone(result.word)
        case.assertIn(result.subset, minimal)
        for drop in range(len(result.subset)):
            kept = result.subset[:drop] + result.subset[drop+1:]
            case.assertFalse(contradiction(rows, kept))


class ParityAudit(unittest.TestCase):
    def test_exhaustive_sequences(self):
        for width, lengths in ((0, range(5)), (1, range(5)), (2, range(5)), (3, range(4))):
            for length in lengths:
                for rows in product(kinds(width), repeat=length):
                    compare(self, list(rows))

    def test_exhaustive_subsets(self):
        rows = kinds(2)
        for size in range(len(rows)+1):
            for chosen in combinations(rows, size):
                compare(self, list(chosen))

    def test_seeded(self):
        rng = Random(20261217)
        for _ in range(1500):
            choices = kinds(rng.randrange(6))
            compare(self, [rng.choice(choices) for _ in range(rng.randrange(8))])

    def test_empty(self):
        self.assertEqual(audit([]), (True, None, 0, 0, 0))
        self.assertEqual(audit([(0, 0)]), (True, None, 0, 0, 0))
        self.assertEqual(audit([(0, 0), (5, 0), (0, 0)]), (True, None, 0, 1, 3))
        self.assertEqual(audit([(0, 1)]).subset, (0,))
        self.assertEqual(audit([(3, 1), (3, 1), (0, 1)]).subset, (2,))

    def test_duplicate_masks_opposite_signs(self):
        rows = [(0b1011, 0), (0b0011, 1), (0b1011, 1), (0b1011, 0)]
        self.assertEqual(audit(rows).subset, (0, 2))
        compare(self, rows)
        compare(self, rows[:1] + rows[3:] + rows[1:3])

    def test_tetrahedron(self):
        faces = [(0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5)]
        rows = rows_from_checks({face: 0 for face in faces})
        self.assertEqual([mask for mask, _ in rows], [11, 21, 38, 56])
        self.assertEqual(audit(rows), (True, None, 0, 3, 6))
        twisted = audit(rows[:3] + [(56, 1)])
        self.assertEqual(twisted.subset, (0, 1, 2, 3))
        compare(self, rows[:3] + [(56, 1)])
        cycle = audit(rows + [(0b101101, 1)])
        self.assertEqual(cycle.subset, (0, 2, 4))
        self.assertTrue(audit(rows + [(0b101101, 0)]).consistent)
        path = audit(rows + [(0b000101, 1)])
        self.assertTrue(path.consistent)
        self.assertEqual((path.word & 0b000101).bit_count() % 2, 1)

    def test_least_found_is_not_least_overall(self):
        rows = [(1, 0), (2, 0), (3, 0), (3, 1)]
        self.assertEqual(audit(rows).subset, (0, 1, 3))
        self.assertEqual(brute(rows, 2)[2], [(2, 3), (0, 1, 3)])
        longer = rows + [(4, 1), (4, 0)]
        self.assertEqual(audit(longer).subset, (4, 5))

    def test_accepts_iterators_and_rejects_bad_rows(self):
        rows = [(5, 1), (6, 0)]
        self.assertEqual(audit(iter(rows)), audit(rows))
        for bad in ([(-1, 0)], [(1, 2)], [(1, -1)], [(True, 0)], [(1, 1.0)]):
            with self.assertRaises(ValueError):
                audit(bad)

    def test_learned_triangle_constraints(self):
        rng = Random(4096)
        edges = list(combinations(range(4), 2))
        offset = rng.getrandbits(6)
        columns = [0]*6
        for t in range(512):
            x = rng.getrandbits(4)
            word = offset ^ sum((((x >> a) ^ (x >> b)) & 1) << j
                                for j, (a, b) in enumerate(edges))
            for j in range(6):
                columns[j] |= (((word >> j) & 1) ^ (rng.randrange(10) == 0)) << t
        checks = learn(columns, 512)
        self.assertEqual(len(checks), 4)
        rows = rows_from_checks(checks)
        self.assertTrue(audit(rows).consistent)
        flipped = rows[:3] + [(rows[3][0], rows[3][1] ^ 1)]
        self.assertEqual(audit(flipped).subset, (0, 1, 2, 3))


if __name__ == '__main__':
    unittest.main()
