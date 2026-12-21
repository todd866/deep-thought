"""Explore all reachable depth vectors on a finite prefix with a frozen neighbour."""
from fractions import Fraction as F
from collections import deque

def log(carry, count, sample):
    q = carry + sample
    pulse = int(q >= 1)
    return q-pulse, count+pulse

def attempt(cells, i):
    tag, now, _, carry, count = cells[i]
    right, v, old, _, _ = cells[i+1]
    if (tag+2)%3 in (cells[max(0,i-1)][0], right):
        return cells
    sample = (now + (v if tag == right else old))/2
    new = ((tag+1)%3, sample, now, *log(carry,count,sample))
    return cells[:i]+(new,)+cells[i+1:]

def check(values):
    n = len(values)-1
    initial = tuple((0,F(v),F(v),0,0) for v in values)
    table = [initial]
    for d in range(1,n+1):
        row = []
        for a,b in zip(table[-1],table[-1][1:]):
            v = (a[1]+b[1])/2
            row.append((d%3,v,a[1],*log(a[3],a[4],v)))
        table.append(row)
    root = (0,)*(n+1)
    seen,queue = {root: initial},deque([root])
    attempts = 0
    while queue:
        d = queue.popleft()
        for i in range(n):
            attempts += 1
            new = attempt(seen[d],i)
            active = d[i] <= min(d[max(0,i-1)],d[i+1])
            e = d[:i]+(d[i]+active,)+d[i+1:]
            assert all(abs(a-b)<=1 for a,b in zip(e,e[1:]))
            assert new[i] == table[e[i]][i]
            if e in seen:
                assert new == seen[e]
            else:
                seen[e] = new
                queue.append(e)
    assert tuple(range(n,-1,-1)) in seen
    return len(seen),attempts

print([check(v) for v in ([0,2,-8,26,0,1,-1,0,3,0], [1]*10, [-1,0,1,1,2,-2,0,0,1,2])])
