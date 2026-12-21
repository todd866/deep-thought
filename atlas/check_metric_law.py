"""Exact legal-site scheduling. State enumeration is independent of the inverse."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations


def graph(n, links):
    adj = [{n,n+1} for _ in range(n)] + [set(range(n)),set(range(n))]
    for i,j in links:
        adj[i].add(j)
        adj[j].add(i)
    return adj


def advance(adj, states):
    n = len(adj)-2
    nxt = defaultdict(Counter)
    for h,mass in states.items():
        choices = [i for i,row in enumerate(adj) if all(h[i]<=h[j] for j in row)]
        for i in choices:
            z = 'H' if i<n else 'AB'[i-n]
            nxt[z][h[:i]+(h[i]+1,)+h[i+1:]] += mass/len(choices)
    return nxt


def waiting(adj):
    n = len(adj)-2
    states = {(0,)*(n+2):Q(1)}
    for letter in 'H'*(n-1)+'AB':
        states = advance(adj,states)[letter]
    norm = sum(states.values())
    assert len(states) == n and set(states.values()) == {norm/n}
    p = []
    for _ in range(n+2):
        nxt = advance(adj,states)
        p.append((sum(nxt['A'].values())+sum(nxt['B'].values()))/norm)
        states = nxt['H']
    assert not states and not p[0] and sum(p)==1
    return p[1:]


def invert(p):
    n = len(p)-1
    rank = []
    prev = Q(0)
    for s,mass in enumerate(p):
        value = mass/(2*(n+1-s))
        rank.append((n+2-s)*(n+1-s)*(value-prev))
        prev = value
    assert rank[-1]==0 and sum(rank)==1
    return [n*(m+1)*(rank[m]-rank[m+1]) for m in range(n)]


def witness(a,b):
    """Breadth-first by anonymous word length."""
    initial = {(0,)*len(a):Q(1)}
    layer = [('',initial,initial)]
    while layer:
        new = []
        for prefix,l,r in layer:
            left,right = advance(a,l),advance(b,r)
            for z in sorted(set(left)|set(right)):
                u,v = sum(left[z].values()),sum(right[z].values())
                if u!=v:
                    return prefix+z,u,v
                new.append((prefix+z,left[z],right[z]))
        layer = new


if __name__ == '__main__':
    for n in range(1,6):
        pairs = list(combinations(range(n),2))
        laws = set()
        for mask in range(1 << len(pairs)):
            adj = graph(n,[e for k,e in enumerate(pairs) if mask>>k&1])
            p = waiting(adj)
            laws.add(tuple(p))
            hist = Counter(n+1-len(row) for row in adj[:-2])
            assert invert(p) == [hist[j] for j in range(n)]
            if n==4 and mask in (0,63):
                print(mask,[str(q) for q in p])
        print(n,1<<len(pairs),len(laws))
    path = graph(5,[(0,1),(1,2),(2,3),(3,4)])
    triangle = graph(5,[(0,1),(1,2),(0,2),(3,4)])
    assert waiting(path)==waiting(triangle)
    word,u,v = witness(path,triangle)
    print(word,u,v)
