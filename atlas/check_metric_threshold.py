"""Generate simple graphs up to isomorphism. Exact probabilities via integer scales."""
from collections import defaultdict
from itertools import permutations, product
from math import lcm


def canonical(rows):
    groups = defaultdict(list)
    for i, row in enumerate(rows):
        groups[row.bit_count(),tuple(sorted(r.bit_count() for j,r in enumerate(rows) if row>>j&1))].append(i)
    best = None
    for blocks in product(*(permutations(groups[key]) for key in sorted(groups))):
        order = sum(blocks,())
        trial = tuple(sum(((rows[i]>>j)&1)<<k for k,j in enumerate(order)) for i in order)
        if best is None or trial < best:
            best = trial
    return best


def extend(graphs,n):
    return {canonical(tuple(row | (((mask>>i)&1)<<(n-1)) for i,row in enumerate(rows))+(mask,))
            for rows in graphs for mask in range(1<<(n-1))}


def spectrum(rows):
    n = len(rows)
    unit = lcm(*range(1,n+1))
    # probability of visiting each pending site exactly once, scaled by unit^size
    dp = [1]
    totals = [1]+[0]*n
    for mask in range(1,1<<n):
        eligible = sum(bool(mask>>i&1) or not (row&mask) for i,row in enumerate(rows))
        dp.append(sum(dp[mask^(1<<i)] for i in range(n) if mask>>i&1)*(unit//eligible))
        totals[mask.bit_count()] += dp[-1]
    return tuple(totals)


if __name__ == '__main__':
    graphs = {()}
    for n,known in enumerate([1,2,4,11,34,156,1044],1):
        graphs = extend(graphs,n)
        assert len(graphs)==known
        groups = defaultdict(list)
        for g in graphs:
            groups[spectrum(g)].append(g)
        sizes = (len({v[-1] for v in groups}),len(groups))
        assert sizes == [(1,1),(2,2),(4,4),(11,11),(34,34),(152,153),(1013,1016)][n-1]
        print(n,len(graphs),*sizes,flush=True)
