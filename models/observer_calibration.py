"""Exact average one-bit hit rate under isotropic probing, odd d >= 3."""
from fractions import Fraction as F
from math import comb, isqrt
from functools import lru_cache


@lru_cache(None)
def integral(m, t, power):
    """Integrate z^power (1-z²)^m from zero to t."""
    return sum((-1)**j * comb(m, j) * t**(2*j+power+1) / (2*j+power+1)
               for j in range(m+1))


def hit(d, radius):
    if d < 3 or d % 2 == 0 or not 0 <= radius <= F(1, 2):
        raise ValueError("expected odd dimension >=3 and radius in [0,1/2]")
    r = F(radius)
    m = (d-3)//2
    b = F(1, 2)-r
    c = 1-b
    mass = integral(m, F(1), 0)
    tail = mass - integral(m, c, 0)
    if r:
        area = integral(m, c, 1) - integral(m, b, 1)
        tail += (area-b*(integral(m, c, 0)-integral(m, b, 0)))/(2*r)
    return tail/(2*mass)


def trials(p):
    """Floating estimate for the trial count at miss probability 1/3."""
    from math import log, log1p, ceil
    return ceil(-log(3)/log1p(-float(p)))


if __name__ == "__main__":
    for d in (17, 65, 257, 1025):
        radii = (0, F(3, 8), F(1, 2)-F(1, isqrt(d-1)), F(1, 2))
        print(d, [format(trials(hit(d, r)), ".6g") for r in radii])
