"""Rational log enclosures and independent enumeration of temporal laws."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from check_loop_sharing import atanh_bounds


def log_bounds(x):
    lo, hi = atanh_bounds((x-1)/(x+1), 30)
    return 2*lo, 2*hi


def check():
    a,b = log_bounds(F(2))
    c,d = log_bounds(F(41,18))
    assert F(693,1000) < a < b < F(694,1000)
    assert F(137070,10**6) < 16*(a+c)/177 < 16*(b+d)/177 < F(137071,10**6)
    assert F(31594,10**6) < 43*(c-b)/177 < 43*(d-a)/177 < F(31595,10**6)
    for fixed in (False,True):
        pairs = [Counter() for _ in range(10)]
        gains = [F(0)]*10
        for x in product((0,1), repeat=11):
            flips = sum(i != j for i,j in zip(x,x[1:]))
            if fixed and flips not in (0,10):
                continue
            prob = F(1 if flips else 9,20) if fixed else F(9**(10-flips),2*10**10)
            apart = F(18,59) if x[0] else F(2,3)
            for i in range(10):
                pairs[i][x[i],x[i+1]] += prob
                gains[i] += prob*apart*(-c if x[i+1] else a)
        for law in pairs:
            assert all(law[i,j] == F(9 if i==j else 1,20) for i,j in product((0,1), repeat=2))
        for i,g in enumerate(gains,1):
            corr = (F(4,5) if i%2 else 1) if fixed else F(4,5)**i
            assert g == (16*(a+c)*corr-43*(c-a))/177
        print("fixed rule" if fixed else "fresh flips", [round(float(sum(gains[:j])),6) for j in (1,6,7,8)])


if __name__ == "__main__":
    check()
