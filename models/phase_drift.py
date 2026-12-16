"""One-bit direction measurements in a uniformly randomized polynomial reference.

All coefficients, volumes and probabilities are exact integers or fractions.
The implementation is for the earliest informative block with separated ends.
"""
from fractions import Fraction as F
from math import comb, factorial


def stencil(k, degree):
    """Coefficients of (z-1)^degree * (1-2z^k+z^(k+1))."""
    if degree < 0 or k < degree+2:
        raise ValueError("require degree >= 0 and width >= degree+2")
    out = [0]*(k+degree+2)
    for i in range(degree+1):
        a = (-1)**(degree-i)*comb(degree, i)
        out[i] += a
        out[k+i] -= 2*a
        out[k+i+1] += a
    return tuple(out)


def taps(k, degree):
    return tuple((i, c) for i, c in enumerate(stencil(k, degree)) if c)


def half_density(n, x):
    """Density for n independent uniform variables on [-1/4,1/4]."""
    if n < 2:
        raise ValueError("density here requires at least two variables")
    u = 2*F(x) + F(n, 2)
    if not 0 < u < n:
        return F(0)
    return F(2, factorial(n-1))*sum((-1)**j*comb(n, j)*(u-j)**(n-1)
                                     for j in range(int(u)+1))


def moment(n):
    """Sign product under a zero-sum constraint on n uniform turns."""
    return sum(half_density(n, t) for t in range(-n//4, n//4+1))-1


def accuracy(degree):
    if degree < 0:
        raise ValueError("require nonnegative reference degree")
    return F(1, 2)+abs(moment(2*degree+3))/4


if __name__ == "__main__":
    for degree in range(5):
        print(f"degree={degree} readings={2*degree+3} "
              f"moment={moment(2*degree+3)} accuracy={float(accuracy(degree)):.5%}")
