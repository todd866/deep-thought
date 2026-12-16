"""Independent controls for the finite GF(2) atlas."""

import unittest
from collections import Counter
from itertools import combinations, product

from atlas import Complex, boundary, examples, simplex, torus_cover


def subsets(items):
    for k in range(len(items) + 1):
        yield from map(set, combinations(items, k))


class AtlasTest(unittest.TestCase):
    def check(self, k, marked, expected):
        kind, support = k.solve(marked)
        self.assertEqual(kind, expected)
        self.assertTrue(k.verify(marked, kind, support))
        return support

    def test_every_tetrahedral_charge_against_brute_force(self):
        k, _ = simplex(2)
        possible = Counter()
        for values in product((0, 1), repeat=6):
            x = dict(zip(k.levels[1], values))
            possible[frozenset(f for f in k.levels[2]
                               if sum(x[s] for s in combinations(f, 2)) % 2)] += 1
        self.assertEqual(sorted(possible.values()), [8] * 8)
        for marked in subsets(k.levels[2]):
            self.check(k, marked, "witness" if frozenset(marked) in possible else "obstruction")

    def test_simplex_boundaries_and_all_single_equation_deletions(self):
        for d in range(1, 6):
            k, charged = simplex(d)
            self.assertEqual(k.betti(), [1] + [0] * (d - 1) + [1])
            for marked in subsets(k.levels[-1]):
                self.check(k, marked, "witness" if len(marked) % 2 == 0 else "obstruction")
            for removed in k.levels[-1]:
                rest = Complex.from_facets(set(k.levels[-1]) - {removed})
                self.assertEqual(rest.betti(), [1] + [0] * d)
                self.check(rest, charged - {removed}, "witness")

    def test_same_face_counts_same_charges_opposite_answers(self):
        for d in range(2, 6):
            a, marks = torus_cover(True, d)
            b, other_marks = torus_cover(False, d)
            self.assertEqual(marks, other_marks)
            self.assertEqual(list(map(len, a.levels)), list(map(len, b.levels)))
            for k in (a, b):
                # Every codimension-one face appears in exactly two facets.
                self.assertEqual({2}, set(Counter(s for f in k.levels[-1]
                                                  for s in boundary(f)).values()))
            self.assertEqual(a.betti(), [1] + [0] * (d - 2) + [2, 1])
            self.assertEqual(b.betti(), ([2, 4, 2] if d == 2
                                         else [1] + [0] * (d - 3) + [1, 4, 2]))
            self.check(a, marks, "witness")
            obstruction = self.check(b, marks, "obstruction")
            self.assertEqual(len(obstruction) * 2, len(b.levels[-1]))
            # Same complex and Betti numbers, both charges now on one sheet.
            self.check(b, set(b.levels[-1][:2]), "witness")

    def test_certificate_tampering(self):
        for connected in (False, True):
            k, marked = torus_cover(connected, d=3)
            kind, support = k.solve(marked)
            self.assertFalse(k.verify(marked, kind, support[:-1]))
            self.assertFalse(k.verify(marked, kind, support + (support[0],)))
            self.assertFalse(k.verify(set(), kind, support))
            self.assertFalse(k.verify(marked, kind, ((999,),)))

    def test_exported_certificates_against_exported_equations(self):
        for row in examples(4, systems=True):
            variables = set(row["variables"])
            self.assertEqual(len(variables), row["f_vector"][-2])
            laws = {law["label"]: law for law in row["equations"]}
            self.assertEqual(len(laws), row["f_vector"][-1])
            cert = set(row["certificate"])
            for law in laws.values():
                self.assertLessEqual(set(law["variables"]), variables)
            if row["result"] == "witness":
                self.assertLessEqual(cert, variables)
                for law in laws.values():
                    self.assertEqual(len(cert.intersection(law["variables"])) % 2, law["rhs"])
            else:
                residual = set()
                charge = False
                for name in cert:
                    residual.symmetric_difference_update(laws[name]["variables"])
                    charge ^= laws[name]["rhs"]
                self.assertFalse(residual)
                self.assertTrue(charge)

    def test_invalid_inputs(self):
        for bad in [[], [(0,)], [(1, 1)], [(0, 1), (0, 1, 2)]]:
            with self.assertRaises(ValueError):
                Complex.from_facets(bad)
        with self.assertRaises(ValueError):
            simplex(2)[0].solve({(2, 4, 6)})


if __name__ == "__main__":
    unittest.main()
