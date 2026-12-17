"""Exact binary certificates for approximate isolated-pair ambiguity."""
from math import sqrt


def multiply(a,b):
    """Polynomial multiplication modulo X^5+X^2+1 over binary coefficients."""
    out = 0
    while b:
        if b&1:
            out ^= a
        b >>= 1
        a <<= 1
        if a&32:
            a ^= 37
    return out


def generator():
    """Fifteen masks of 1024 bits, one per bit of the label."""
    rows = [0]*15
    for x in range(32):
        for y in range(32):
            column = x | (y<<5) | (multiply(x,y)<<10)
            for i in range(15):
                rows[i] |= ((column>>i)&1) << (32*x+y)
    return rows


def word(rows,label):
    if not 0<=label<1<<len(rows):
        raise ValueError("invalid label")
    out = 0
    while label:
        bit = label & -label
        out ^= rows[bit.bit_length()-1]
        label ^= bit
    return out


def certificate(rows,width):
    """Histogram of dot numerators for all nonzero label differences."""
    if width<=0 or not rows or any(r<0 or r.bit_length()>width for r in rows):
        raise ValueError("invalid binary generator")
    hist = {}
    vector = 0
    for i in range(1,1<<len(rows)):
        # Consecutive Gray labels differ at the least significant set bit of i.
        vector ^= rows[(i & -i).bit_length()-1]
        q = width-2*vector.bit_count()
        hist[q] = hist.get(q,0)+1
    return hist


def excess(z,rho):
    """Payoff above coincidence for transverse dot z and cone sine rho."""
    if not -1<=z<=1 or not 0<rho<=1/8:
        raise ValueError("invalid geometry")
    s = rho*sqrt((1-z)*(2-rho*rho*(1-z)))
    return s/(8*(sqrt(1+s)+1))


if __name__=="__main__":
    print(certificate(generator(),1024))
