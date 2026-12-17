"""Exact classical completion for two logical axes and a transverse parity."""
from fractions import Fraction as F
from itertools import product

SIGNS = tuple(product((-1, 1), repeat=2))


def laws(first, second, c):
    """Within a parity sector return d[answer,word] and signed offsets t."""
    x, u = map(F, first)
    y, v = map(F, second)
    if x*x + u*u > 1 or y*y + v*v > 1 or abs(c) > 1:
        raise ValueError("outside the observable or correlation range")
    d = [[(1+a*x*i)*(1+b*y*j)/4 for i, j in SIGNS] for a, b in SIGNS]
    t = [a*b*u*v*c/4 for a, b in SIGNS]
    return d, t


def completion(d, t):
    """Allocate the +1 half of each word via exact augmenting paths."""
    n = len(d)
    if len(t) != n or not n or any(len(row) != 4 for row in d):
        raise ValueError("expected one entry per answer and word")
    source, sink = n+4, n+5
    cap = {}
    for k in range(4):
        cap[source, k] = F(1, 2)
        if sum(row[k] for row in d) != 1:
            raise ValueError("word law is not normalized")
    if sum(t):
        raise ValueError("offsets must sum to zero")
    for a, row in enumerate(d):
        mass = sum(map(F, row))/2
        if min(row) < 0 or mass < 2*abs(t[a]):
            raise ValueError("negative probability")
        cap[a+4, sink] = mass + 2*t[a]
        for k in range(4):
            cap[k, a+4] = F(row[k])
    residual = dict(cap)
    while True:
        pred = {source: None}
        queue = [source]
        for i in queue:
            for j in range(sink+1):
                if j not in pred and residual.get((i, j), 0) > 0:
                    pred[j] = i
                    queue.append(j)
        if sink not in pred:
            break
        j = sink
        path = []
        while j != source:
            path.append((pred[j], j))
            j = pred[j]
        amount = min(residual[e] for e in path)
        for i, j in path:
            residual[i, j] -= amount
            residual[j, i] = residual.get((j, i), 0) + amount
    if any(residual[source, k] for k in range(4)):
        raise ValueError("incompatible marginals")
    plus = [[2*residual.get((a+4, k), 0) for k in range(4)] for a in range(n)]
    minus = [[2*d[a][k]-plus[a][k] for k in range(4)] for a in range(n)]
    return minus, plus
