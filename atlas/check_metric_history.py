"""Enumerate endpoint words using only unit-edge guards, never hidden schedule counts."""
from collections import deque
from itertools import product


def words(adj, n, horizon):
    zero = (0,)*len(adj)
    todo = deque([(zero,())])
    seen = {(zero,())}
    out = set()
    saturated = set()
    while todo:
        h, w = todo.popleft()
        out.add(w)
        if h[0] == 0 and h[-1] == n:
            saturated.add(sum(h))
        if len(w) == horizon:
            continue
        for i, links in enumerate(adj):
            if any(h[i] > h[j] for j in links):
                continue
            e = h[:i]+(h[i]+1,)+h[i+1:]
            z = w + (int(i != 0),) if i in (0,len(h)-1) else w
            if (e,z) not in seen:
                seen.add((e,z))
                todo.append((e,z))
    return out, saturated


for n in range(1,4):
    line = [[j for j in range(n+1) if abs(i-j)==1] for i in range(n+1)]
    cube = [[i ^ (1 << k) for k in range(n)] for i in range(2**n)]
    a, cost_a = words(line,n,7)
    b, cost_b = words(cube,n,7)
    expected = {w for size in range(8) for w in product(range(2),repeat=size)
                if all(abs(2*sum(w[:k])-k) <= n for k in range(1,size+1))}
    assert a == b == expected
    assert cost_a == {n*(n+1)//2} and cost_b == {n*2**(n-1)}
    print(n, len(a), cost_a, cost_b)
