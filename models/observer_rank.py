"""Offset clocks at m=12. The starting offset is fixed before sampling."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

from .observer_compact import EPS, _candidate, check_sine, dot, sine
from .observer_ticks import MODEL, TICK_ERROR

PHASES = tuple(F(40*j+1,760) for j in range(1,19))
SIZE = 18
BITS = 36
TAIL = EPS/768
DRIFT = EPS/128


def rank_cap(n, size=12):
    """Each signed residue pair supplies at most two real columns."""
    if n < 1 or size < 1:
        raise ValueError
    freq = Counter(min(pow(2,j,n), (-2**j)%n) for j in range(size))
    return sum(min(count, 1 if (2*k)%n == 0 else 2) for k,count in freq.items())


@lru_cache(None)
def design():
    check_sine()
    matrix = [[sine(t)*sine(t*2**j) for j in range(SIZE)] for t in PHASES]
    inverse = _candidate(matrix)
    gain = sum(abs(x) for row in inverse for x in row)
    defect = sum(abs(dot(row,col)-(i==j))*F(1,4**j)
                 for i,row in enumerate(inverse) for j,col in enumerate(zip(*matrix)))
    margin = DRIFT+F(16,3)*TICK_ERROR+F(4,2**BITS)+F(1,2**37)+MODEL+TAIL
    bound = gain*margin+defect+TAIL
    if bound > EPS:
        raise ArithmeticError("offset inverse fails the error certificate")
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
