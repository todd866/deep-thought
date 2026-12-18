"""Small exact coupling polytopes and finite schedules for late questions."""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, lcm, prod
from atlas.late_query import schedule, retention


def vertices(targets):
    """Enumerate basic feasible solutions for two or three binary flags."""
    d = len(targets)
    if d not in (2, 3) or any(not isinstance(x,F) or not 0 < x < 1 for x in targets):
        raise ValueError("use two or three interior Fraction marginals")
    seen = set()
    for masks in combinations(product((0,1), repeat=d), d+1):
        matrix = [[F(1)]*(d+2)]
        matrix.extend([F(row[i]) for row in masks]+[x] for i,x in enumerate(targets))
        for i in range(d+1):
            pivot = next((k for k in range(i,d+1) if matrix[k][i]), None)
            if pivot is None:
                break
            matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
            matrix[i] = [x/matrix[i][i] for x in matrix[i]]
            for j in range(d+1):
                if i != j:
                    matrix[j] = [x-matrix[j][i]*y for x,y in zip(matrix[j],matrix[i])]
        else:
            if all(row[-1] >= 0 for row in matrix):
                key = tuple((z,row[-1]) for z,row in zip(masks,matrix) if row[-1])
                if key not in seen:
                    seen.add(key)
                    yield dict(key)


def minimisers(targets):
    """Compare entropy by integer products on a common denominator."""
    candidates = list(vertices(targets))
    n = lcm(*(p.denominator for c in candidates for p in c.values()))
    if n > 10000:
        raise ValueError("common denominator too large for this small example")
    def score(c):
        return prod(int(n*p)**int(n*p) for p in c.values())
    scores = list(map(score,candidates))
    best = max(scores)
    return [c for c,x in zip(candidates,scores) if x == best]


def realise(m, coupling):
    """Round masses then turn on missing flags to meet each marginal."""
    targets = [sum(p*z[i] for z,p in coupling.items()) for i in range(len(next(iter(coupling))))]
    w = len(schedule(m, targets))
    rows = [list(z) for z,p in coupling.items() for _ in range(int(p*w))]
    rows.extend([list(next(iter(coupling))) for _ in range(w-len(rows))])
    for i,t in enumerate(targets):
        need = ceil(w*t/retention(w)**m)-sum(row[i] for row in rows)
        for row in rows:
            if need <= 0:
                break
            if not row[i]:
                row[i] = 1
                need -= 1
    return tuple(map(tuple,rows))
