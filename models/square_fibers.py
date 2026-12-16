"""Move the vulnerable row prefixes by causal permutations of the row labels."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

if __package__:
    from .square_parity import step, seeds
else:
    from square_parity import step, seeds


def wildcard(prefix):
    # Use disjoint pairs of earlier messages on odd ticks 3,5,7,...
    if len(prefix) < 2 or len(prefix)%2:
        return 2
    return (2*prefix[-2]+prefix[-1])%3


def replay(rows,key):
    """Even key, uniform columns. Return word and loss masses by word."""
    if not rows or len(key)!=len(rows) or sum(key)%2:
        raise ValueError("positive horizon and matching even key required")
    paths = {(): (F(1),False)}
    loss = Counter()
    for t,(i,k) in enumerate(zip(rows,key,strict=True)):
        nxt = {}
        for w,(mass,seen) in paths.items():
            row = (i-wildcard(w)+2)%3
            for bit,p in step(row,k,t==len(rows)-1,seen,True,F(1)):
                if not p:
                    continue
                word = w+(bit,)
                nxt[word] = mass*p,seen or row==2
                if row == (bit^k):
                    if t != len(rows)-1:
                        raise AssertionError("early loss")
                    loss[word] += mass*p/3
        paths = nxt
    return {w:v[0] for w,v in paths.items()},loss


def risks(n):
    """(earlier rows, earlier messages) -> final loss given that context."""
    out = Counter()
    keys = dict(seeds(n))
    for rows in product(range(3),repeat=n):
        law = Counter()
        for key,p in keys.items():
            messages,loss = replay(rows,key)
            for w,mass in messages.items():
                law[w] += p*mass
            for w,mass in loss.items():
                out[rows[:-1],w[:-1]] += p*mass*2**(n-1)/3
        if len(law)!=2**n or set(law.values())!={F(1,2**n)}:
            raise AssertionError((rows,law))
    return out


def forced(prefix,key):
    """Choose the non-wildcard row that forces each requested message."""
    if len(key)!=len(prefix)+1 or sum(key)%2:
        raise ValueError("one final pad bit required")
    return tuple((wildcard(prefix[:t])+1+(1-(bit^key[t])))%3
                 for t,bit in enumerate(prefix))
