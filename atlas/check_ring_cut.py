"""Compare enumerated local schedules to the static depth criterion."""
from collections import deque
from itertools import product

n = 9
root = (0,)*(n+1)
queue = deque([root])
ways = {root: 1}
while queue:
    d = queue.popleft()
    for i in range(n):
        if d[i] > min(d[max(0,i-1)],d[i+1]):
            continue
        e = d[:i]+(d[i]+1,)+d[i+1:]
        if e not in ways:
            ways[e] = 0
            queue.append(e)
        ways[e] += ways[d]

static = set()
for slopes in product((-1,0,1),repeat=n):
    h = [0]
    for v in slopes:
        h.append(h[-1]+v)
    if min(h) >= 0:
        static.add(tuple(reversed(h)))
assert static == set(ways)
for d in static:
    tags = [v%3 for v in d]
    h = [0]
    for i in reversed(range(n)):
        h.append(h[-1]+(tags[i]-tags[i+1]+1)%3-1)
    assert tuple(reversed(h)) == d
top = tuple(range(n,-1,-1))
print(len(static), "distinct cuts. Successful orders reaching",top,":",ways[top])

from functools import cache

@cache
def reverse_count(d):
    if d == root:
        return 1
    result = 0
    for i in range(n):
        if d[i] == 0:
            continue
        prev = d[:i]+(d[i]-1,)+d[i+1:]
        if prev in static:
            result += reverse_count(prev)
    return result

assert reverse_count(top) == ways[top] == 9089652103099495366221612
assert all(reverse_count(d) == ways[d] for d in static)
print("Reverse counts agree at every cut.")
