from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from . import square_freedom as audit
    from .test_square_intervals import bridge
else:
    import square_freedom as audit
    from test_square_intervals import bridge


def square(values):
    return [(i,j,F(p,16),F(p,16)) for (i,j),p in zip(
        ("ab","bc","cd","da","aa","dd"), values, strict=True)]


class FreedomTests(unittest.TestCase):
    def test_identical_threshold_distinct_geometry(self):
        a = audit.geometry(square((2,4,2,4,3,3)))
        b = audit.geometry(square((4,2,4,3,2,2)))
        for result in (a,b):
            proof = result["optimum"]
            self.assertEqual(F(proof["ratio"]), 2**proof["degree"])
        self.assertEqual(a["modes"], [{"a":1,"b":-1,"c":1,"d":-1}])
        self.assertEqual(b["fixed"], list("abcd"))
        self.assertEqual((a["codimension"],b["codimension"]), (3,4))

    def test_nonforced_contact(self):
        rows = [("a","b",1,2), ("b","c",1,2)]
        result = audit.geometry(rows)
        self.assertEqual(result["dimension"], 3)
        self.assertEqual(result["forced"]["lower"], [])
        self.assertGreater(result["inward"]["a"]+result["inward"]["b"], 0)
        # A different optimum can land on the opposite boundary.
        proof = result["optimum"]
        proof["squares"] = dict.fromkeys("abc","2")
        other = audit.geometry(rows, proof)
        self.assertEqual(other["forced"], result["forced"])
        self.assertLess(other["inward"]["a"]+other["inward"]["b"], 0)
        proof["squares"]["b"] = "0"
        with self.assertRaises(ValueError):
            audit.geometry(rows, proof)

    def test_disconnected_tied_obstructions(self):
        rows = bridge(0)+[(i+"2", j+"2", a,b) for i,j,a,b in bridge(0)]
        result = audit.geometry(rows)
        self.assertEqual(len(result["fixed"]), 12)
        self.assertEqual(sum(map(len, result["forced"].values())), 14)

    def test_ternary_directions(self):
        # All input rows meet at the all-ones assignment. Test each signed
        # contact pattern independently of the graph traversal.
        edges = ("ab", "bc", "ca", "aa", "cd")
        moves = [dict(zip("abcd",v)) for v in product((-1,0,1), repeat=4)]
        for types in product((-1,0,1), repeat=len(edges)):
            rows = [(i,j,1 if t <= 0 else F(1,2),1 if t >= 0 else 2)
                    for (i,j),t in zip(edges,types)]
            result = audit.geometry(rows)
            possible = [m for m in moves if all(
                (m[i]+m[j])*t <= 0 if t else m[i]+m[j] == 0
                for (i,j),t in zip(edges,types))]
            forced = [k for k,(i,j) in enumerate(edges)
                      if all(m[i]+m[j] == 0 for m in possible)]
            for side,sign in (("upper",1), ("lower",-1)):
                self.assertEqual(result["forced"][side],
                                 [k for k in forced if types[k]*sign >= 0])
            tangent = [m for m in moves if all(
                m[edges[k][0]]+m[edges[k][1]] == 0 for k in forced)]
            self.assertEqual(len(tangent), 3**result["dimension"])
