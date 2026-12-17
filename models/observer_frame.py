"""Two rounds of harmonic sensing. Phase arguments are exact fractions of a turn."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from .observer_binary import _observe


def plan(m):
    if type(m) is not int or m < 2:
        raise ValueError("need m >= 2")
    k = (m.bit_length()+1)//2
    last = m+2+(k+1)//2
    n = 3
    while n < 3*(last-1):
        n *= 3
    counts = tuple(max(6,2*(m-i)+k+9) for i in range(last+1))
    return last, n, counts, (last+1).bit_length(), 16*(1<<k)*4**m


def _atan_inv(q):
    x = D(1)/q
    term, total, j = x, D(0), 1
    while total+term/j != total:
        total += term/j
        term *= -x*x
        j += 2
    return total


def _sin(x):
    term, total, j = x, D(0), 1
    while total+term != total:
        total += term
        term *= -x*x/((j+1)*(j+2))
        j += 2
    return total


def recover(m, ask):
    last,n,counts,bits,den = plan(m)
    def first(i,h):
        return ask(F(1,4)+(F(1,2**(i+2)) if i else 0),h)
    _,c = _observe(last,first,counts,den)
    with localcontext() as ctx:
        ctx.prec = 2*last+40
        pi = 16*_atan_inv(5)-4*_atan_inv(239)
        sine = [_sin(2*pi*r/n) for r in range(n)]
        freq = [pow(2,j,n) for j in range(last-1)]
        projection = [D(0)]*len(freq)
        for r in range(n):
            phase = F(r+(n if 2*r < n else 0),4*n)
            t = 2*pi*phase.numerator/phase.denominator
            carrier = _sin(t)
            row = [sine[(r*f)%n] for f in freq]
            offset = 2+c[0]*carrier+c[1]*_sin(2*t)
            estimate = carrier*(offset+sum(x*y for x,y in zip(row,c[2:])))
            width = D(last+2)/den
            for _ in range(bits):
                bit = ask(phase,estimate)
                if type(bit) is not bool:
                    raise TypeError("one Boolean required")
                width /= 2
                estimate += width if bit else -width
            residual = estimate/carrier-offset
            for j,x in enumerate(row):
                projection[j] += x*residual
        return c[:2]+tuple(2*x/n for x in projection)
