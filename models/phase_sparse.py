"""Find the first dependence among four readings in an affine phase reference.

Use integer row elimination on the actual recurrence. No drift-canceling
polynomial or precomputed schedule enters the search.
"""
from fractions import Fraction
from math import gcd


def phase_rows(width, last):
    """Dependence on initial turns, ignoring translations."""
    if width < 2 or last < 0:
        raise ValueError("require width >= 2 and nonnegative last tick")
    rows = [tuple(int(i == j) for i in range(width)) for j in range(width)]
    while len(rows) <= last:
        rows.append(tuple(map(sum, zip(*rows[-width:]))))
    return rows[:last+1]


def residual(rows, j, t):
    """Remove the affine interpolant through ticks zero and j, scaled by j."""
    vec = tuple(j*(c-a)-t*(b-a) for a, b, c in zip(rows[0], rows[j], rows[t]))
    scale = gcd(*vec)
    if not scale:
        raise ValueError("three dependent readings")
    if next(v for v in vec if v) < 0:
        scale = -scale
    return tuple(v//scale for v in vec), scale


def first_four(width, last):
    """Return the first dependent times and a primitive signed relation, if any."""
    rows = phase_rows(width, last)
    seen = {}
    for t in range(2, last+1):
        for j in range(1, t):
            key, s = residual(rows, j, t)
            if (j, key) in seen:
                u, r = seen[j, key]
                coeffs = (s*(u-j)-r*(t-j), r*t-s*u, s*j, -r*j)
                g = gcd(*coeffs)
                if coeffs[0] > 0:
                    g = -g
                return (0, j, u, t), tuple(c//g for c in coeffs)
            seen[j, key] = t, s
    return None


def cyclic_accuracy(width, q):
    """Best equal-prior accuracy at 0,k,k+1 for an intrinsically cyclic clock."""
    if q < 2 or width < 3:
        raise ValueError("require width >= 3 and q >= 2")
    g = gcd(q, width-1)
    return 1-Fraction(gcd(g, 2), 2*g)


if __name__ == "__main__":
    for width in (3, 4, 5, 10, 20):
        print(width, first_four(width, 3*width))
