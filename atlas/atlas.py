"""Finite, pure simplicial complexes and top-degree parity constraints over F₂."""

import argparse
import json
from dataclasses import dataclass
from itertools import combinations


def boundary(face):
    """Codimension-one faces. The ordinary boundary of a vertex is zero."""
    if len(face) > 1:
        yield from combinations(face, len(face) - 1)


def eliminate(rows, rhs=0):
    """Row-echelon basis and the first inconsistent combination, as bitsets."""
    pivots = {}
    obstruction = 0
    for index, mask in enumerate(rows):
        bit = (rhs >> index) & 1
        support = 1 << index
        while mask:
            column = mask.bit_length() - 1
            if column not in pivots:
                pivots[column] = mask, bit, support
                break
            row, value, provenance = pivots[column]
            mask ^= row
            bit ^= value
            support ^= provenance
        if not mask and bit and not obstruction:
            obstruction = support
    return pivots, obstruction


@dataclass(frozen=True)
class Complex:
    # levels[k] is a sorted tuple of k-simplices, each a sorted vertex tuple.
    levels: tuple

    @classmethod
    def from_facets(cls, facets):
        top = tuple(sorted({tuple(sorted(f)) for f in facets}))
        if not top or len(top[0]) < 2:
            raise ValueError("expected positive dimension")
        if any(len(set(f)) != len(f) or len(f) != len(top[0]) for f in top):
            raise ValueError("expected pure facets with distinct vertices")
        levels = [top]
        while len(levels[-1][0]) > 1:
            levels.append(tuple(sorted({s for f in levels[-1] for s in boundary(f)})))
        return cls(tuple(reversed(levels)))

    def incidence(self, k):
        """Each row lists the (k−1)-faces in the boundary of one k-simplex."""
        index = {s: i for i, s in enumerate(self.levels[k - 1])}
        return [sum(1 << index[s] for s in boundary(f)) for f in self.levels[k]]

    def betti(self):
        ranks = [0] + [len(eliminate(self.incidence(k))[0])
                       for k in range(1, len(self.levels))] + [0]
        return [len(faces) - ranks[k] - ranks[k + 1]
                for k, faces in enumerate(self.levels)]

    def solve(self, marked):
        """Find x with δx = marked, or z with ∂z = 0 and ⟨z, marked⟩ = 1."""
        k = len(self.levels) - 1
        if not set(marked).issubset(self.levels[k]):
            raise ValueError("charges must be top-dimensional faces")
        rhs = sum(1 << i for i, f in enumerate(self.levels[k]) if f in marked)
        pivots, obstruction = eliminate(self.incidence(k), rhs)
        if obstruction:
            return "obstruction", tuple(f for i, f in enumerate(self.levels[k])
                                        if (obstruction >> i) & 1)
        # Each pivot is the highest set bit of its row. Free variables are zero.
        solution = 0
        for i, (row, value, _) in sorted(pivots.items()):
            solution |= (value ^ ((row & solution).bit_count() % 2)) << i
        return "witness", tuple(s for i, s in enumerate(self.levels[k - 1])
                                if (solution >> i) & 1)

    def verify(self, marked, kind, support):
        """Replay a certificate using face sets alone, independently of elimination."""
        top = set(self.levels[-1])
        if not set(marked) <= top or len(support) != len(set(support)):
            return False
        chosen = set(support)
        if kind == "witness" and chosen <= set(self.levels[-2]):
            return all(sum(s in chosen for s in boundary(f)) % 2 == (f in marked)
                       for f in top)
        if kind == "obstruction" and chosen <= top:
            odd = set()
            for f in chosen:
                odd.symmetric_difference_update(boundary(f))
            return not odd and len(chosen.intersection(marked)) % 2 == 1
        return False


def simplex(d, puncture=False):
    """Boundary of a (d+1)-simplex, optionally with one facet removed."""
    if d < 1:
        raise ValueError("d must be positive")
    facets = list(combinations(range(d + 2), d + 1))
    if puncture:
        facets.pop()
    return Complex.from_facets(facets), {facets[0]}


def torus_cover(connected, d=2, length=3):
    """Two sheets of a periodic triangular grid. Only the horizontal seam varies."""
    if length < 3 or d < 2:
        raise ValueError("cover needs length ≥ 3 and dimension ≥ 2")

    def vertex(sheet, x, y):
        if connected and x == length:
            sheet ^= 1
        return (sheet * length + x % length) * length + y % length

    facets, marked = [], set()
    for sheet in (0, 1):
        for x in range(length):
            for y in range(length):
                a, b, c, e = (vertex(sheet, x + i, y + j)
                              for i, j in ((0, 0), (1, 0), (0, 1), (1, 1)))
                facets.extend([(a, b, e), (a, c, e)])
                if x == y == 0:
                    marked.add((a, b, e))
    # Suspension takes the join with two isolated points. Lift marks to one cone.
    for step in range(d - 2):
        apex = 2 * length ** 2 + 2 * step
        facets = [f + (v,) for f in facets for v in (apex, apex + 1)]
        marked = {f + (apex,) for f in marked}
    return Complex.from_facets(facets), marked


def label(prefix, face):
    return prefix + "_".join(map(str, face))


def report(name, pair, certificates=False, systems=False):
    complex_, marked = pair
    kind, support = complex_.solve(marked)
    if not complex_.verify(marked, kind, support):
        raise ArithmeticError(f"bad certificate for {name}")
    out = dict(case=name, dimension=len(complex_.levels) - 1,
               f_vector=list(map(len, complex_.levels)), betti_F2=complex_.betti(),
               marked=sorted(marked), result=kind, support_size=len(support))
    if certificates:
        out["support"] = support
    if systems:
        out["variables"] = [label("x", f) for f in complex_.levels[-2]]
        out["equations"] = [
            dict(label=label("f", f), variables=[label("x", s) for s in boundary(f)],
                 rhs=f in marked)
            for f in complex_.levels[-1]
        ]
        prefix = "x" if kind == "witness" else "f"
        out["certificate"] = [label(prefix, f) for f in support]
    return out


def examples(max_dim, certificates=False, systems=False):
    for d in range(2, max_dim + 1):
        for name, pair in [
            ("simplex_boundary", simplex(d)),
            ("punctured_boundary", simplex(d, puncture=True)),
            ("joined_sheets", torus_cover(True, d)),
            ("separate_sheets", torus_cover(False, d)),
        ]:
            yield report(name, pair, certificates, systems)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-dim", type=int, default=4)
    parser.add_argument("--certificates", action="store_true")
    parser.add_argument("--systems", action="store_true",
                        help="emit named Boolean variables, equations and certificates")
    args = parser.parse_args()
    if args.max_dim < 2:
        parser.error("--max-dim must be at least 2")
    for row in examples(args.max_dim, args.certificates, args.systems):
        print(json.dumps(row, separators=(",", ":")))
