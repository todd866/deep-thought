"""Phase-lock exclusions and smooth product controls. Angles are radians."""
from fractions import Fraction
from math import atan, cos, pi, prod, sqrt


def cap(n):
    if n < 3:
        raise ValueError("need at least three phases")
    return .58*(2/pi)**(n-3)


def gate(t, delta):
    return cos(t)/sqrt(cos(t)**2 + delta**2)


def density(angles):
    delta = 1/(10*len(angles))
    return 1 + .9*prod(gate(t, delta) for t in angles)


def product_correlation(n):
    return .9*(2*atan(10*n)/pi)**n


def threshold_sign(e):
    """Exact sign of G(e) - 1/2 at an interior rational noise."""
    if not isinstance(e, Fraction) or not 0 < e <= Fraction(1, 2):
        raise ValueError("need rational noise in (0, 1/2]")
    d = e.denominator

    def power(x):
        # 2 raised to 3d times binary entropy.
        k = int(3*d*x)
        assert k == 3*d*x
        return Fraction((3*d)**(3*d), k**k * (3*d-k)**(3*d-k))

    lhs = power(Fraction(2, 3))*power(e)
    rhs = 2**(2*d)*power((2-e)/3)
    return (lhs > rhs) - (lhs < rhs)
