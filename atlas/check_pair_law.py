"""Exact probe budgets for two phase-unknown periodic signals."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations

words = ("--0+-+0+0--+-++", "---++-+0-0+-+0+")
# Use the integer primitives in PairLaw.lean as an independent transcription check.
levels = ((2,1,0,0,1,0,1,1,2,2,1,0,1,0,1),(3,2,1,0,1,2,1,2,2,1,1,2,1,2,2))
for w,q in zip(words,levels):
    assert w == ''.join('0+-'[q[(i+1)%15]-q[i]] for i in range(15))
rows = tuple(w[i:]+w[:i] for w in words for i in range(15))
assert len(set(rows)) == 30

def hist(group, cols):
    return Counter(tuple(w[i] for i in cols) for w in rows[15*group:15*(group+1)])

def score(cols):
    return 15 + (hist(0,cols)-hist(1,cols)).total()

@cache
def adaptive(ids, k, start):
    """start=-1 for random access, otherwise enforce increasing probe times."""
    naive = max(sum((i//15)==b for i in ids) for b in range(2))
    if not k or naive==len(ids):
        return naive
    best = naive
    for j in range(max(0,start),15):
        parts = [tuple(i for i in ids if rows[i][j]==v) for v in '-0+']
        if max(map(len,parts))==len(ids):
            continue
        total = sum(adaptive(p,k-1,-1 if start<0 else j+1) for p in parts)
        best = max(best,total)
        if best==len(ids):
            break
    return best

expected = [(15,15,15),(15,15,15),(22,24,24),(26,30,30),(30,30,30)]
for k in range(1,6):
    fixed, cols = max((score(c),c) for c in combinations(range(15),k) if c[0]==0)
    online, free = (adaptive(tuple(range(30)),k,s) for s in (0,-1))
    print(k,fixed,online,free,cols)
    assert (fixed,online,free) == expected[k-1]

def first_loss(w):
    scale = 10**18
    lo = hi = 3*scale
    for n,v in enumerate(w+w[:2],1):
        def step(a):
            x = Q(a,scale)
            y = (27*x-x**3)/24 + Q(5,6)*('-0+'.index(v)-1)
            return min(3,max(-3,y))*scale
        # Clipped map is increasing on the entire state interval.
        lo,hi = step(lo)//1, -((-step(hi))//1)
        assert -3*scale <= lo <= hi <= 3*scale
        if hi < 0:
            return n
        assert lo>0

assert [first_loss(w) for w in rows[15:]] == [3,*range(17,3,-1)]
