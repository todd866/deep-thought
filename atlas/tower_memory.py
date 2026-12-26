"""Rational upper bounds on independent splice probability. No floating logs."""
from fractions import Fraction as F
from math import prod

PRIMES = (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59)


def gap(p, m):
    """Largest gap of {j log2 p mod 1 : 0 <= j <= m}, rounded up."""
    unit = 1 << 64
    power = 1
    grid = [unit, 2*unit]
    for _ in range(m):
        power *= p
        grid.append((power << 64) >> (power.bit_length()-1))
    grid.sort()
    # Every true mantissa is in [x,x+1) in scaled units. Use
    # log2(y/x) <= 2(y-x)/x, then round up to a common denominator.
    return min(F(1), F(max((2*(y+1-x)*unit+x-1)//x
                            for x, y in zip(grid, grid[1:])), unit))


def splice(k):
    if not 1 <= k <= len(PRIMES)+1:
        raise ValueError("supply 1 to 17 dyadic levels")
    return F(1, 2**(k-1))*prod(min(1, 2*gap(PRIMES[i], 2**(k-i-1)))
                                for i in range(k-1))


def states(k):
    p = splice(k)
    return (p.denominator+p.numerator-1)//p.numerator


if __name__ == '__main__':
    for k in (4, 8, 10, 12, 14):
        print(2**k, states(k), (states(k)-1).bit_length())
