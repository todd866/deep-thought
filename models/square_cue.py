"""Pair-only advice in triple CHSH. The three inputs label 01, 02, 12."""
from fractions import Fraction as F
from math import sqrt, log2

PLANAR = (5+sqrt(3))/8
IDEAL = (2+sqrt(2))/4


def layers(channel):
    """Rows are conditional cue laws given the three pairs, in that order."""
    rows = [tuple(map(F,row)) for row in channel]
    if (len(rows)!=3 or len(set(map(len,rows)))!=1 or
            any(sum(row)!=1 or min(row)<0 for row in rows)):
        raise ValueError("need three probability rows of equal length")
    full = single = before = after = F(0)
    double = [F(0)]*3
    for col in zip(*rows):
        x,y,z = sorted(col)
        full += x
        double[col.index(x)] += 2*(y-x)/3
        single += (z-y)/3
        before += z/3
        after += (2*z+y)/6
    return full,tuple(double),single,before,after


def ceiling(guess, *, private=False, index=True):
    """Maximum with shared time sharing. Private assumes a common plane."""
    base = F(1,2) if index else F(1,3)
    if not base <= guess <= 1:
        raise ValueError("guess probability outside its range")
    slope = 3 if private else (4 if index else 6)
    return PLANAR+(IDEAL-PLANAR)*min(1,slope*(guess-base))


def information(channel):
    """I(pair; cue) in bits under the uniform prior."""
    layers(channel)
    return sum(x/3*log2(3*x/sum(col)) for col in zip(*channel) for x in col if x)


EXCLUDE = ((0,F(1,2),F(1,2)),(F(1,2),0,F(1,2)),(F(1,2),F(1,2),0))
PRIVATE = ((F(1,2),F(1,2)),(1,0),(0,1))
