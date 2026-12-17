"""A 12-bit phase index with a fixed quarter-tick offset at m = 12."""
from fractions import Fraction as F
from functools import lru_cache

from .observer_compact import EPS, _candidate, check_sine, dot, sine
from .observer_ticks import MODEL, NOISE, TAIL

SIZE = 13
BITS = 33
INDEX = (1024,)+tuple(1024+2**(10-j) for j in range(1,11))+(3072,1023)
PHASES = tuple(F(4*k+1,2**14) for k in INDEX)


@lru_cache(None)
def design():
    check_sine()
    if any((t*2**13)%1 != F(1,2) for t in PHASES):
        raise ArithmeticError("tail no longer vanishes")
    matrix = [[sine(t)*sine(t*2**j) for j in range(SIZE)] for t in PHASES]
    inverse = _candidate(matrix)
    gain = sum(abs(x) for row in inverse for x in row)
    defect = sum(abs(dot(row,col)-(i==j))*F(1,4**j)
                 for i,row in enumerate(inverse) for j,col in enumerate(zip(*matrix)))
    bound = gain*(F(4,2**BITS)+NOISE+MODEL)+defect+TAIL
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
