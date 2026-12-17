"""Exact induced infinity-to-one gain for small rational matrices."""
from fractions import Fraction as F
from math import lcm


from functools import lru_cache
from .observer_compact import EPS, DRIFT, _candidate, check_sine, dot, sine
from .observer_ticks import MODEL, TICK_ERROR

def gain(matrix):
    """Maximize the dual sign sum with the last row sign fixed positive."""
    if not matrix or not matrix[0] or len({len(r) for r in matrix}) != 1:
        raise ValueError("need a nonempty rectangular matrix")
    scale = lcm(*(x.denominator for row in matrix for x in row))
    rows = [[int(scale*x) for x in row] for row in matrix]
    columns = list(map(sum,zip(*rows)))
    best = sum(map(abs,columns))
    previous = 0
    for k in range(1, 1 << (len(rows)-1)):
        current = k ^ (k >> 1)
        flip = current ^ previous
        change = -2 if current & flip else 2
        row = rows[flip.bit_length()-1]
        columns = [a+change*b for a,b in zip(columns,row)]
        best = max(best,sum(map(abs,columns)))
        previous = current
    return F(best,scale)


PHASES = tuple(F(81*j+20,81*19) for j in range(19))
BITS = 33
KEEP = 14
FIT = 18


@lru_cache(None)
def design():
    check_sine()
    matrix = tuple(tuple(sine(t)*sine(t*2**j) for j in range(FIT)) for t in PHASES)
    cols = tuple(zip(*matrix))
    proposal = _candidate([[dot(x,y) for y in cols] for x in cols])
    # Fit 18 harmonics, but only reconstruct the first 14.
    inverse = tuple(tuple(F(round(dot(x,y)*2**52),2**52) for y in matrix)
                    for x in proposal[:KEEP])
    defect = sum(abs(dot(row,col)-(i==j))*F(1,4**j)
                 for i,row in enumerate(inverse) for j,col in enumerate(cols))
    margin = DRIFT+F(16,3)*TICK_ERROR+F(4,2**BITS)+F(1,2**37)+MODEL+EPS/768
    bound = gain(inverse)*margin+defect+EPS/12
    if bound > EPS:
        raise ArithmeticError("joint error certificate failed")
    return inverse,bound


def recover(ask):
    inverse,_ = design()
    data = []
    for t in PHASES:
        mid,width = F(0),F(4)
        for _ in range(BITS):
            bit = ask(t,mid)
            if type(bit) is not bool:
                raise TypeError("expected one comparison bit")
            width /= 2
            mid += width if bit else -width
        data.append(mid-2*sine(t))
    return tuple(dot(row,data) for row in inverse)
