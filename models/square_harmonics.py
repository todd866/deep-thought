"""Line phases live modulo pi. Pair draws here use independent labels."""
from cmath import exp
from math import cos, fsum, isfinite, pi, sqrt


LIMIT = .5+sqrt(2)/8+1/(2*pi)


def law(masses):
    points = tuple(masses)
    if not points or any(not isfinite(a) or not isfinite(w) or w<0 for a,w in points):
        raise ValueError("expected finite angles and nonnegative masses")
    total = fsum(w for a,w in points)
    if total<=0:
        raise ValueError("positive total mass required")
    return tuple((a%pi,w/total) for a,w in points)


def pair(delta):
    return .5+sqrt(2)/8*(1+cos((delta%pi-pi/2)/2))


def independent(masses):
    p = law(masses)
    return fsum(x*y*pair(a-b) for a,x in p for b,y in p)


def regular(n):
    """Uniform complete graph on n distinct labels, no diagonal."""
    if type(n) is not int or n<2:
        raise ValueError("need at least two labels")
    return fsum(pair(j*pi/n) for j in range(1,n))/(n-1)


def gap_interval(masses,k):
    """Partial series and analytic tail, evaluated in floating point."""
    if type(k) is not int or k<1:
        raise ValueError("positive integer cutoff required")
    p = law(masses)
    def term(j):
        m = sum(w*exp(2j * j * a) for a,w in p)
        return abs(m)**2/(16*j*j-1)
    partial = fsum(term(j) for j in range(1,k+1))/pi
    return partial,partial+1/(15*pi*k)
