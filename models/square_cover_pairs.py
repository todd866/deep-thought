"""Integrate over independent within-half jitter, enumerating only the seed."""
from math import prod


def bits(k):
    for seed in range(1<<k):
        yield tuple((seed & mask).bit_count()%2 for mask in range(1,1<<k))


def pair_miss(spans):
    """Spans divided by grid width, each crossing arc in the one half."""
    n = len(spans)
    if not n or n & (n+1) or not all(0<=x<=.5 for x in spans):
        raise ValueError("need 2^k-1 normalized spans in [0,1/2]")
    return sum(prod(1-2*x for x,b in zip(spans,row) if b)
               for row in bits(n.bit_length()))/(n+1)


def example():
    from models.square_cover import record, loop
    m = 32
    def frame(t):
        x,y = loop(t)
        return record((x/m**.5,)*m+(y/m**.5,)*m)
    left,right = frame(.25),frame(.75)
    pairs = [(2+i,2+3*m+j) for i in range(m) for j in range(m)][:-1]
    spans = [abs(left[p]-right[p])*m/.05 for p in pairs]
    return prod(1-x for x in spans), pair_miss(spans)


def parity_miss(spans, odd=False):
    """Uniform grid halves conditioned on even or odd total parity."""
    if len(spans)<2 or not all(0<=x<=1 for x in spans):
        raise ValueError("need at least two normalized spans in [0,1]")
    baseline = prod(1-x for x in spans)
    correction = prod(min(x,1-x) for x in spans)
    return baseline-correction if odd else baseline+correction
