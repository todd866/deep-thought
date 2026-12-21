"""Exhaustive periodic examples with exact integer numerators over 2^t."""
from itertools import product

cases = 0
for m in range(1, 7):
    for x in product((-1, 0, 1), repeat=m):
        def neighbour(y):
            return [a+b for a,b in zip(y, y[1:]+y[:1])]

        first = neighbour(x)
        blocks = [[sum((first+first)[i:i+k]) for i in range(m)] for k in range(m+1)]
        twice_c = max(max(row)-min(row) for row in blocks)
        v, e, d = list(x), [0]*m, 1
        for t in range(1, 33):
            v = neighbour(v)
            prior = e
            e = [2*a+b for a,b in zip(prior, v)]
            assert e == [a+b*d for a,b in zip(neighbour(prior), first)]
            d *= 2
            assert max(e)-min(e) <= 2*twice_c*d
            assert sum(e) == t*d*sum(x)
            cases += 1
print(cases, "periodic profile/time checks passed")
