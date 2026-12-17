"""Fixed-length records for the harmonic cube, assuming coefficient access."""
from fractions import Fraction as F


def levels(m):
    if type(m) is not int or m < 0:
        raise ValueError("precision must be a nonnegative integer")
    return tuple(3*(m+1)*4**i for i in range(m, -1, -1))


def bit_bounds(m):
    """Necessary bits by packing, sufficient bits by product cover."""
    from math import prod
    return m*(m-1), (prod(levels(m))-1).bit_length()


def encode(m, prefix):
    sizes = levels(m)
    if len(prefix) != len(sizes):
        raise ValueError("need coefficients 0 through m")
    code = 0
    for x, size in zip(prefix, sizes):
        x = F(x)
        if not -1 <= x <= 1:
            raise ValueError("outside cube")
        code = size*code + min(size-1, (x+1)*size//2)
    return code


def decode(m, code):
    """Midpoint prefix. All remaining coefficients are zero."""
    if type(code) is not int or code < 0:
        raise ValueError("invalid record")
    result = []
    for size in reversed(levels(m)):
        code, index = divmod(code, size)
        result.append(F(2*index+1, size)-1)
    if code:
        raise ValueError("record out of range")
    return tuple(reversed(result))
