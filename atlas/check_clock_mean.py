"""Exact finite checks of the count formula against modular phase samples."""
from fractions import Fraction
from math import lcm


def check(k, d):
    count = 2**k
    observed = Fraction()
    predicted = Fraction()
    for j in range(1, d+1):
        p = 2*j+1
        advance = pow(count, -1, p)
        hits = sum((n*advance) % p == 0 for n in range(1, count+1))
        assert hits == count//p
        observed += Fraction(4*hits, j*count)
        predicted += Fraction(4*(count//p), j*count)
    assert observed == predicted <= Fraction(8, 3)


if __name__ == '__main__':
    for k in range(13):
        for d in (1, 2, 4, 8, 16, 32, 64):
            check(k, d)
    for d in (2, 4, 8, 16):
        n = lcm(*range(3, 2*d+2, 2))
        peak = sum(Fraction(4, j) for j in range(1, d+1))
        mean = sum(Fraction(4, j*(2*j+1)) for j in range(1, d+1))
        print(d, n, float(peak), float(mean))
