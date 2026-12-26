"""Support size for aligned frames with fixed payload and unknown counter phase."""
from functools import cache
from math import prod


@cache
def count(n):
    if n < 1:
        raise ValueError("positive frame count required")
    if n <= 2:
        return (4, 12)[n-1]
    a, b = n//2, (n+1)//2
    return (a+1)*count(b)+(b+1)*count(a)


def dyadic(k):
    if k < 1:
        raise ValueError("use count(1) for a single frame")
    return 3*2**k*prod(2**i+1 for i in range(k))
