"""One-way binary magic-square clues with a persistent reference."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

if __package__:
    from .square_advice import channel, INDICES, MASKS
else:
    from square_advice import channel, INDICES, MASKS


def rotation_law(rows, score=1):
    """Law of a bit string with a single uniform rotation and fresh coins."""
    ch = channel(score,2)
    out = Counter()
    for shift in INDICES:
        law = {(): F(1,3)}
        for i in rows:
            law = {prefix+(m,): mass*p for prefix,mass in law.items()
                   for m,p in enumerate(ch[(i-shift)%3]) if p}
        out.update(law)
    return out


def pad_law(rows, keys):
    """Fixed sacrificed pair. The third row sends an independent fair coin."""
    out = Counter()
    for key,weight in keys.items():
        if len(key) != len(rows):
            raise ValueError("one pad bit per row")
        wild = rows.count(2)
        for coins in product((0,1),repeat=wild):
            it = iter(coins)
            msg = tuple((next(it) if i == 2 else 1-i)^k
                        for i,k in zip(rows,key,strict=True))
            out[msg] += F(weight)/2**wild
    return out


def padded_answers(i,j):
    """Extra independent even mask for the ideal answer distribution."""
    out = Counter()
    for key,g in product((0,1),MASKS):
        a = tuple(-s if i == 0 and t != 2 else s for t,s in enumerate(g[i]))
        for (m,),p in pad_law((i,),{(key,):1}).items():
            target = m^key if j == 2 else 0
            b = tuple(-g[t][j] if t == target else g[t][j] for t in INDICES)
            out[m,a,b] += p/(2*len(MASKS))
    return out


def tv(p,q):
    return sum((abs(p.get(k,0)-q.get(k,0)) for k in set(p)|set(q)),F(0))/2
