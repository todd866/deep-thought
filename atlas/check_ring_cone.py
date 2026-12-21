"""Compute event implications directly from cuts, and numerical support from impulses."""
from check_ring_cut import static, top

events = [(i,k) for i,h in enumerate(top) for k in range(1,h+1)]
cuts = list(static)
masks = {(i,k): sum(1 << r for r,d in enumerate(cuts) if d[i] >= k) for i,k in events}
forced = unordered = 0
for i,k in events:
    for j,l in events:
        a,b = masks[i,k],masks[j,l]
        assert bool(a & b)
        assert (not (a & ~b)) == (l + abs(i-j) <= k)
        forced += not (a & ~b)
        unordered += bool(a & ~b) and bool(b & ~a)
assert unordered % 2 == 0
print(len(events)**2, "ordered pairs,", forced, "implications including identity,", unordered//2, "incomparable pairs")
checks = 0
for j in range(len(top)):
    v = [int(i == j) for i in range(len(top))]
    for t in range(len(top)):
        for i,z in enumerate(v):
            assert (z > 0) == (i <= j <= i+t)
            checks += 1
        v = [a+b for a,b in zip(v,v[1:])]
print(checks, "impulse checks")
