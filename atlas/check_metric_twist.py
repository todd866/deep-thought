"""Enumerate the last two moves after a uniform distinct prefix."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

def law(m, matched):
    n = 2*m
    sites = range(n+2)
    def edge(i,j):
        if max(i,j) >= n:
            return min(i,j) < n
        return (i//m == j//m or i%m == j%m) if matched else i//m != j//m
    adj = [{j for j in sites if i != j and edge(i,j)} for i in sites]
    assert min(map(len,adj)) == m+2
    out = Counter()
    for subset in combinations(sites,m-1):
        missing = set(subset)
        visible = tuple(i in missing for i in (n,n+1))
        def choices(left):
            return [i for i in sites if i in left or adj[i].isdisjoint(left)]
        first = choices(missing)
        for j in first:
            second = choices(missing-{j})
            if j not in missing:
                # Only a hidden site can have repeated. Its neighbours are at 1.
                assert j < n
                second.remove(j)
                assert set(second) == missing
            mass = F(1,comb(n+2,m-1)*len(first)*len(second))
            def tag(i):
                return i if i >= n else ('new' if i in missing else 'old')
            for k in second:
                out[visible,tag(j),'same' if k == j else tag(k)] += mass
    assert sum(out.values()) == 1
    return out

for m in range(3,9):
    a,b = law(m,False),law(m,True)
    gap = F(2,m*comb(2*m+2,m-1))
    key = ((False,False),'new')
    assert b-a == Counter({(*key,'same'):gap})
    assert a-b == Counter({(*key,'old'):gap})
    assert max(s*comb(2*m-s,m+1) for s in range(1,2*m+1)) == comb(2*m-1,m+1)
    print(m, 'first distinction', m+5, 'gap', gap)
