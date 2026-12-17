"""Exact inequalities for the reversible first-sign recorder on a torus."""
from fractions import Fraction as F


def finite_area(n, gap):
    """Normalized area of the initial rectangle for the horizon-specific flow."""
    if n < 1 or not 0 < gap < F(1,2):
        raise ValueError("positive horizon and a gap strictly between 0 and 1/2")
    return (1-2*gap)**2/(2*n+1)


def tube_power(n, p):
    """p-th power of normalized area for the fixed power-law Hamiltonian."""
    if n < 1 or p < 1:
        raise ValueError("positive integer horizon and power required")
    return F(1,32)**p/(1+n*F(9,4)**p)**(p+1)


def flow(x,y,sign,t):
    """Power one in the active chart, reversible while the trajectory stays there."""
    q = 2-sign*x
    stretch = 1+t*q
    if stretch <= 0:
        raise ValueError("past the chart's pole")
    return sign*(2-q/stretch), y*stretch**2


if __name__ == "__main__":
    for n in (1,10,100,1000):
        print(n, F(1,2*n+1), finite_area(n,F(1,100)), tube_power(n,1))


def flat_tube(n):
    """Rational lower area using log(1+2n) <= ceil(log2(1+2n))."""
    if n < 1:
        raise ValueError("positive horizon required")
    bits = (2*n).bit_length()
    return F(1,32)/((1+2*n)*(1+F(9,4)*bits)**2)
