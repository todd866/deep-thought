"""Exact rational checks in full turns."""
from fractions import Fraction as F
from itertools import product


def gap(x):
    return abs(x - round(x))


def blend(d, a):
    return d[0] + a * (d[1] - d[0])


def advance(d):
    return tuple((x+y)/2 for x,y in zip(d, d[1:]+d[:1]))


if __name__ == "__main__":
    count = 0
    for x, y in product((F(i, 32) for i in range(-64, 65)), repeat=2):
        z = (x+y)/2
        if max(map(gap, (x,y,z))) < F(1,4):
            assert round(x)+round(y) == 2*round(z)
            count += 1
    assert advance((F(1,4), F(5,4))) == (F(3,4), F(3,4))
    for k in range(1, 101):
        r = F(1,4*(k+1))
        a = 2*r
        d = (1+2*r, -1+2*r)*2
        assert max(map(gap, d)) == gap(blend(d,a)) == 2*r
        assert advance(d) == (2*r,)*4
        assert max(d)-min(d) > 4*r
        for j in range(1, k+1):
            assert gap(2*j*a) >= 4*r
    print(count, "local transitions and 100 sharp thresholds passed")
