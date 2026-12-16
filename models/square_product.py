"""Combine two-round prefixes with a single final decision."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

if __package__:
    from .square_path import KEYS, COIN, prefix, targets, color, sure
else:
    from square_path import KEYS, COIN, prefix, targets, color, sure

KINDS = ("square","path","split")


@lru_cache(None)
def local(kind,x,w):
    """Compatible keys, with probabilities conditional on the row and message."""
    if kind not in KINDS:
        raise ValueError("unknown block")
    if kind == "square":
        return tuple((k,F(1,2**x.count(2))) for k in KEYS
                     if all(i==2 or i==a^u for i,a,u in zip(x,w,k,strict=True)))
    return tuple((k,p) for k in KEYS
                 if (p:=prefix(*x,k,kind=="split").get(w,0)))


def early_targets(kind,k,w):
    if kind == "square":
        return tuple(1-(u^a) for u,a in zip(k,w,strict=True))
    return targets(k,*w,0,kind=="split")[:2]


def shade(kind,k,w):
    return sum(k) if kind=="square" else color(k,*w,kind=="split")


def bob(kinds,keys,words,c):
    # No row history or indication of which pair Alice used.
    return (sum(shade(t,k,w) for t,k,w in zip(kinds,keys,words,strict=True))+c)%3


def final(kinds,rows,words,keys,r):
    """Alice pairs keys along the first ambiguous block, using her local log."""
    for j,(t,x,w,k) in enumerate(zip(kinds,rows,words,keys,strict=True)):
        choices = local(t,x,w)
        if len(choices)==1:
            continue
        if t=="square":
            bit = x.index(2)
            other = tuple(u^int(i==bit) for i,u in enumerate(k))
        else:
            other, = (h for h,_ in choices if h!=k)
        mate = keys[:j]+(other,)+keys[j+1:]
        lo,hi = sorted((keys,mate))
        for c in (0,1):
            if bob(kinds,lo,words,c)!=r and bob(kinds,hi,words,1-c)!=r:
                return sure(c if keys==lo else 1-c)
        raise AssertionError("bad pairing")
    return COIN


def outcomes(kinds,rows,words,r):
    """Posterior replay given earlier rows, messages and the final row."""
    supports = [local(t,x,w) for t,x,w in zip(kinds,rows,words,strict=True)]
    for items in product(*supports):
        mass = F(1)
        keys = tuple(k for k,_ in items)
        for _,p in items:
            mass *= p
        for c,q in final(kinds,rows,words,keys,r):
            yield c,bob(kinds,keys,words,c),mass*q


def vertices(kinds,words):
    pieces = [tuple(x for x in product(range(3),repeat=2) if len(local(t,x,w))==1)
              for t,w in zip(kinds,words,strict=True)]
    return {sum(x,()) for x in product(*pieces)}
