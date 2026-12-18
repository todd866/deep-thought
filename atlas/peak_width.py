"""Peak register width for several possible late phase questions."""
from fractions import Fraction
from math import ceil, floor, pi, sqrt
from atlas.stream_reader import retention


def floor_bound(m, targets, k):
    """Real lower bound on boundary states. Targets are ideal contrast fractions."""
    d = len(targets)
    if m < 1 or not 1 <= k <= d or not all(0 < t < 1 for t in targets):
        raise ValueError("invalid horizon, rank or target")
    beta = max(0., (sum(targets)-(k-1))/(d-k+1))
    return .5*(m*beta**2/(2*d))**(k/2)


def packed(m, targets, *, adapt=False):
    """Choose a common grid and pack consecutive active intervals in cyclic rows."""
    d = len(targets)
    if not d or m < 1 or not all(0 < t < 1 for t in targets):
        raise ValueError("need interior targets and positive horizon")
    # Use the written decimal fractions for the discontinuous slot choice.
    total = sum(Fraction(str(t)) for t in targets)
    k = floor(total)+1
    # At a near-integer total, an extra slot can cost less than a finer grid.
    if adapt and k < d and k-total <= Fraction(1,4) and m*(k-total)**k < 1:
        k += 1
    q0 = max(max(targets), total/k)
    q = (1+q0)/2
    w = max(2, ceil(pi*sqrt(m/(6*(1-q)))), ceil(d/(k-total/q)))
    factor = retention(w)**m
    counts = [ceil(t*w/factor) for t in targets]
    if max(counts) > w or sum(counts) > k*w:
        raise ArithmeticError("grid precision insufficient")
    rows = [[False]*d for _ in range(w)]
    start = 0
    for j, count in enumerate(counts):
        for pos in range(start,start+count):
            rows[pos%w][j] = True
        start += count
    return tuple(map(tuple,rows))


def width(masks):
    """One disjoint copy of the active sum space for each distinct mask."""
    return sum(len(masks)**sum(row) for row in set(masks))


def variance_floor(m, d, k):
    """Boundary lower bound for target sum k and at least four rounds."""
    if not (m >= 4 and 1 <= k < d):
        raise ValueError("need m >= 4 and 1 <= k < d")
    # Use floor(m/4) outer intervals and >=m/2 middle steps.
    q = m//4
    beta = 1/(d-k+1)
    return .5*(m*q*beta**2/(96*d*d))**(k*(k+1)/(4*k+2))


def integer_floor(m, d, k):
    """Lower bound from maximal projected score at integer total k."""
    if not (m >= 1 and 1 <= k < d):
        raise ValueError("need m >= 1 and 1 <= k < d")
    return (m/(16*d*d))**((k+1)/2)


def tolerance(h, d, k, states):
    """Score tolerance used in the simultaneous small-ball estimate."""
    if not (1 <= k < d and 0 < h <= d-k and states >= 1):
        raise ValueError("invalid surplus or dimension")
    return (h/states**2)**(1/(k+1))/(4*d)


def weighted_bounds(m, deficits):
    """Analytic lower bound and sufficient per-stream grids for sum deficits < 1.

    Use rational deficits so the small slack is never computed as 1 - target
    in machine precision. Grid rounding uses an exact upper bound on pi.
    """
    from math import isqrt, prod
    ds = tuple(Fraction(str(x)) for x in deficits)
    c = 1 - sum(ds)
    d = len(ds)
    if type(m) is not int or m < 1 or not d or min(ds) <= 0 or c <= 0:
        raise ValueError("positive rounds and deficits with sum below one required")
    weights = [1+c/(4*d*x) for x in ds]
    # Square of the width lower bound, kept rational until the final ceiling.
    square = (c/(4+c))**2 * prod(m*c*w/(1+c/4) for w in weights)

    def ceil_root(r):
        return isqrt((r.numerator-1)//r.denominator)+1

    return ceil_root(square), tuple(ceil_root(Fraction(22,7)**2*m/(6*x)) for x in ds)
