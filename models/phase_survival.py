"""Bounds for small exact closure errors of a uniformly initialized torus clock."""
from fractions import Fraction as F


def impulse(width, extra):
    if type(width) is not int or width < 2 or type(extra) is not int or extra < 0:
        raise ValueError("require integer width >= 2 and extra >= 0")
    a = [1]
    for _ in range(extra):
        a.append(sum(a[-width:]))
    return a[-1]


def run_bound(width, length, tolerance, starts=1):
    """Upper probability over a prespecified set of candidate starts."""
    b = F(tolerance)
    if not 0 <= b < F(1, 4):
        raise ValueError("tolerance must be nonnegative and strictly below a quarter turn")
    if type(starts) is not int or starts < 1 or type(length) is not int or length < 1:
        raise ValueError("require positive integer length and number of starts")
    growth = impulse(width, max(0, length-width))
    return min(F(1), starts*(2*b)**min(width, length)/growth)


def lift(x):
    return (F(x)+F(1, 2))%1-F(1, 2)


def trace(seed, length):
    """Simulate closures directly, using centered representatives."""
    if len(seed) < 2 or length < 1:
        raise ValueError("require a seed of width >= 2 and positive length")
    xs = list(map(lift, seed))
    while len(xs) < length:
        xs.append(lift(sum(xs[-len(seed):])))
    return tuple(xs[:length])


if __name__ == "__main__":
    for n in (4, 8, 12, 16, 20, 24):
        p = run_bound(4, n, F(1, 8))
        print(n, impulse(4, n-4), p, float(p))
