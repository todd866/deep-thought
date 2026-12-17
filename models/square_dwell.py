"""Uniform lower bounds for a two-phase readout, using integer arithmetic."""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import isqrt

SCALE = 10**15


def lower_mass(n, p):
    """Round binomial masses down, starting at a mode to avoid tiny seeds."""
    a, b = p.numerator, p.denominator - p.numerator
    mode = (n + 1) * a // (a + b)
    w = [0] * (n + 1)
    w[mode] = SCALE
    for k in range(mode, n):
        w[k+1] = w[k] * (n-k) * a // ((k+1)*b)
    for k in range(mode, 0, -1):
        w[k-1] = w[k] * k * b // ((n-k+1)*a)
    upper = sum(w) + n*(n+1)
    return [v*SCALE//upper for v in w]


def axis(n, left, right):
    lo = lower_mass(n, (6+left)/10)
    hi = lower_mass(n, (6+right)/10)
    return list(map(min, lo, hi))


def bands(n):
    squares = [10000*(10*k-6*n)**2 for k in range(n+1)]
    order = sorted(range(n+1), key=squares.__getitem__)
    values = [squares[k] for k in order]
    return order, [(bisect_left(values, (34*n)**2-x),
                    bisect_right(values, (86*n)**2-x)) for x in squares]


def correct(table, first, second, steady):
    order, cuts = table
    totals = [0]
    for i in order:
        totals.append(totals[-1]+second[i])
    inside = sum(w*(totals[j]-totals[i]) for w, (i,j) in zip(first, cuts))
    return inside if steady else sum(first)*totals[-1]-inside


def certify(n=1024, cells=128):
    """Minimum over phase enclosures for squared radii 0, 1/2, 1."""
    table = bands(n)
    zero = lower_mass(n, Fraction(3,5))
    result = [correct(table, zero, zero, False)]
    for steady in (True, False):
        unit = 10**8
        root = isqrt(unit**2//2) if steady else unit
        low, high = Fraction(root, unit), Fraction(root+int(steady), unit)
        result.append(radial_bound(n, cells, low, high, steady, table))
    return tuple(Fraction(v, SCALE**2) for v in result)


def radial_bound(n, cells, low, high, steady, table):
    """Lower numerator for an entire closed annulus of mean vectors."""
    worst = SCALE**2
    for j in range(cells):
        a, b = Fraction(j,cells), Fraction(j+1,cells)
        x = low*(1-b*b)/(1+b*b), high*(1-a*a)/(1+a*a)
        y = low*2*a/(1+a*a), high*2*b/(1+b*b)
        first, second = ([axis(n, u, v), axis(n, -v, -u)] for u,v in (x,y))
        worst = min(worst, *(correct(table, f, g, steady)
                             for f in first for g in second))
    return worst


if __name__ == "__main__":
    print([v*10000//1 for v in certify()], "basis points (rounded down)")
