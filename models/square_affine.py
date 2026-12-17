"""Reduce affine column scores to diagonal, parity and single tilted site terms."""
from fractions import Fraction as F
from math import prod


def ratio(part, whole):
    return F(part, whole) if whole else F(0)


def reduction(axes, masks):
    """Return (weight, type, three (diagonal coefficient, transverse coefficient)).
    Each diagonal coefficient multiplies the corresponding computational parity.
    Signs on the output cells are suppressed throughout.
    """
    n = len(axes)
    full = (1 << n)-1
    a,b,c = masks
    if (n < 3 or a ^ b ^ c or not all(0 <= k <= full for k in masks)
            or not all(z >= 0 and u >= 0 and z*z+u*u == 1 for z,u in axes)):
        raise ValueError("expected a legal column and nonnegative unit axes")

    def diag(k):
        return prod(z for j,(z,_) in enumerate(axes) if k >> j & 1)

    def row(d, t=0):
        return tuple((d[k], t if k == full else 0) for k in masks)

    if full not in masks:
        yield 1, "word", row({k:diag(k) for k in masks})
        return
    t = prod(u for _,u in axes)
    if 0 in masks:
        p = diag(full)
        yield p, "word", row({0:1, full:1})
        yield 1-p, "sign", row({0:1, full:0}, ratio(t,1-p))
        return
    i,j = sorted((k for k in masks if k != full), key=int.bit_count)
    x,y = diag(i), diag(j)
    if i.bit_count() == 1:
        u = axes[i.bit_length()-1][1]
        yield y, "word", row({i:x, j:1, full:x})
        yield 1-y, "tilt", row({i:x, j:0, full:0}, ratio(t,1-y))
    else:
        yield x*y, "word", row({i:1, j:1, full:1})
        yield x*(1-y), "word", row({i:1, j:0, full:0})
        yield (1-x)*y, "word", row({i:0, j:1, full:0})
        r = (1-x)*(1-y)
        yield r, "sign", row({i:0, j:0, full:0}, ratio(t,r))
