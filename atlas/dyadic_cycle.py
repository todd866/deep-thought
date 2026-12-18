"""Exact minimum cycle size for a dyadic prefix with limiting rate 1/3."""


def count(n):
    """Parity of the exponent of two, counted over indices 1 through n."""
    if n < 0:
        raise ValueError("negative length")
    total,sign = 0,1
    while n:
        n >>= 1
        total += sign*n
        sign = -sign
    return total


def first_conflict(p):
    """First index where the infinite word disagrees with its shift by p."""
    if p <= 0:
        raise ValueError("positive period required")
    q = p & -p
    t = p//q+1
    odd = ((t & -t).bit_length()-1)%2
    return p+(q if odd else 2*q)


def minimum_period(n):
    c = count(n)
    # A longer period can complete both symbol counts with a free suffix.
    best = 3*max(n//3+1,c,(n-c+1)//2)
    # For q the largest power of two dividing p, n-2q < p <= n.
    # There is at most one multiple of 3q in this interval.
    q = 1
    while 3*q <= n:
        p = n//(3*q)*(3*q)
        if p % (2*q) and n < first_conflict(p) and 3*count(p) == p:
            best = min(best,p)
        q *= 2
    return best


def read(n,p,j):
    """Output at positive index j on a feasible cycle of length p."""
    if j < 1 or p < 1:
        raise ValueError("positive index and period required")
    i = (j-1)%p+1
    if i <= n:
        return count(i)-count(i-1)
    return int(i-n <= p//3-count(n))


def fit_period(bits,p):
    """Optimal rate-1/3 Hamming fit. None marks an unobserved position."""
    if p <= 0 or p % 3:
        raise ValueError("period must be a positive multiple of three")
    savings = [0]*p
    ones = 0
    for i,b in enumerate(bits):
        if b is None:
            continue
        if b not in (0,1):
            raise ValueError("expected bits or None")
        ones += b
        savings[i%p] += 2*b-1
    selected = sorted(range(p),key=savings.__getitem__,reverse=True)[:p//3]
    cycle = bytearray(p)
    for i in selected:
        cycle[i] = 1
    return ones-sum(savings[i] for i in selected),bytes(cycle)


def limiting_error(states):
    """Minimum limiting mismatch fraction over reversible rate-1/3 cycles."""
    from fractions import Fraction
    if states < 3:
        raise ValueError("at least three states required")
    q = 1 << ((states//3).bit_length()-1)
    return Fraction(4,9*q)
