"""Exhaust all hidden graphs up to four sites. A,B are visible, H is anonymous."""
from itertools import combinations
from collections import Counter
from math import factorial


def counts(n, edges, word):
    states = Counter({(0,)*(n+2):1})
    for s in word:
        after = Counter()
        for h,ways in states.items():
            for i in (range(n) if s == 'H' else [n+(s == 'B')]):
                if all(h[i] <= h[j] for j in edges[i]):
                    e = h[:i]+(h[i]+1,)+h[i+1:]
                    after[e] += ways
        states = after
    return sum(states.values())


def language(n, edges, horizon):
    states = {((0,)*(n+2),'')}
    words = {''}
    for _ in range(horizon):
        after = set()
        for h,w in states:
            for i in range(n+2):
                if all(h[i] <= h[j] for j in edges[i]):
                    e = h[:i]+(h[i]+1,)+h[i+1:]
                    z = w+('H' if i < n else 'AB'[i-n])
                    after.add((e,z))
                    words.add(z)
        states = after
    return words


for n in range(1,5):
    pairs = list(combinations(range(n),2))
    for mask in range(1 << len(pairs)):
        adj = [set((n,n+1)) for _ in range(n)] + [set(range(n)),set(range(n))]
        for k,(i,j) in enumerate(pairs):
            if mask >> k & 1:
                adj[i].add(j)
                adj[j].add(i)
        words = language(n,adj,7)
        if mask == 0:
            baseline = words
        assert words == baseline
        missing = len(pairs)-mask.bit_count()
        assert counts(n,adj,'H'*(n-1)+'ABH') == factorial(n-1)*(n+2*missing)
    print(n, 1 << len(pairs), len(baseline))
