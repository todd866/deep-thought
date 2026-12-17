"""Two terminals joined by internally disjoint positive-weight paths."""
from fractions import Fraction as F
from math import asin, fsum, isfinite, pi, sin, sqrt


def paths_checked(paths):
    paths = tuple(tuple(row) for row in paths)
    if (not paths or any(not row for row in paths)
            or any(x<=0 or not isfinite(x) for row in paths for x in row)
            or sum(len(row)==1 for row in paths)>1):
        raise ValueError("require a simple network of positive paths")
    return paths


def path_solution(row, total):
    if total == 0:
        return 0.,(0.,)*len(row)
    least = min(row)
    ratios = [least/x for x in row]
    lo,hi = 0.,sin(total/2)
    for _ in range(52):
        mid = (lo+hi)/2
        if 2*fsum(asin(mid*r) for r in ratios)<total:
            lo = mid
        else:
            hi = mid
    return least*hi,tuple(2*asin(hi*r) for r in ratios)


def solve(paths):
    """Return game deficit, even-path total and individual angular costs."""
    rows = paths_checked(paths)
    s = fsum(x for row in rows for x in row)
    def evaluate(t):
        return [path_solution(row,pi/2-t if len(row)%2 else t) for row in rows]
    parity = {len(row)%2 for row in rows}
    if len(parity)==1:
        t = pi/2 if 1 in parity else 0.
    else:
        lo,hi = 0.,pi/2
        for _ in range(52):
            t = (lo+hi)/2
            if fsum((-1)**len(row)*q[0] for row,q in zip(rows,evaluate(t)))<0:
                lo = t
            else:
                hi = t
        t = (lo+hi)/2
    angles = [q[1] for q in evaluate(t)]
    loss = fsum(w*sin(d/4)**2 for row,a in zip(rows,angles) for w,d in zip(row,a))
    return sqrt(2)*loss/(4*s),t,angles


def terminal_sensitivity_squared(paths):
    rows = paths_checked(paths)
    mass = sum(F(w) for row in rows for w in row)
    conductance = [F(0),F(0)]
    for row in rows:
        conductance[len(row)%2] += 1/sum(1/F(w) for w in row)
    if not all(conductance):
        return float('inf')
    return mass*sum(1/c for c in conductance)/4


def vertex_sensitivity_squared(n,edges,root):
    """Exact diagonal of inverse normalized signless Laplacian, connected input."""
    if not 0<=root<n:
        raise ValueError("invalid root")
    matrix = [[F(0)]*n+[F(i==root)] for i in range(n)]
    mass = F(0)
    for i,j,w in edges:
        if not (0<=i<n and 0<=j<n and i!=j and w>0):
            raise ValueError("invalid edge")
        mass += F(w)
        for a in (i,j):
            for b in (i,j):
                matrix[a][b] += F(w)
    for i in range(n):
        if not matrix[i][i]:
            return float('inf')
        matrix[i] = [q/matrix[i][i] for q in matrix[i]]
        for j in range(n):
            if j!=i:
                m = matrix[j][i]
                matrix[j] = [x-m*y for x,y in zip(matrix[j],matrix[i])]
    return mass*matrix[root][-1]
