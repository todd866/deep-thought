"""Exact periodic sanity checks, with integer numerators over a power of two."""
from itertools import product

checks = 0
backsteps = 0
for m in range(1, 7):
    for x in product((-1, 0, 1), repeat=m):
        def twice_average(row):
            return [a+b for a,b in zip(row,row[1:]+row[:1])]

        spatial = twice_average(x)
        weight = sum(x)
        if weight > 0 and min(spatial) < 0:
            backsteps += 1
        blocks = [[sum((spatial*2)[a:a+n]) for a in range(m)] for n in range(1,m+1)]
        bound = 2*max(max(row)-min(row) for row in blocks)
        for n,row in enumerate(blocks,1):
            assert all(abs(m*b-2*n*weight) <= 2*m*bound for b in row)
        states = [[0]*m]
        v = list(x)
        for t in range(1,41):
            v = twice_average(v)
            e = [2*a+b for a,b in zip(states[-1],v)]
            states.append(e)
            assert sum(e) == (t*weight << t)
            assert max(e)-min(e) <= (bound << t)
            for s in (0,1,7,19):
                if s >= t:
                    continue
                n = t-s
                lo,hi = min(states[n]) << s, max(states[n]) << s
                for a,b in zip(states[s],e):
                    delta = b-(a << n)
                    assert lo <= delta <= hi
                    assert abs(m*delta-(n*weight << t)) <= (m*bound << t)
                    if n*weight >= m*(bound+1):
                        assert delta >= 1 << t
                    checks += 1
assert backsteps
print(checks, "interval checks passed.", backsteps, "positive-rate words start with a local reversal.")
