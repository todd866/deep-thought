"""Exact isolated-edge classification for acute rational rays of diameter < pi/4."""
from fractions import Fraction
from itertools import combinations


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def _checked(rays):
    v = [tuple(map(Fraction,row)) for row in rays]
    if len(v)<3 or any(not dot(a,a) for a in v):
        raise ValueError("need at least three nonzero rays")
    for a,b in combinations(v,2):
        if dot(a,b)<=0 or 2*dot(a,b)**2<=dot(a,a)*dot(b,b):
            raise ValueError("diameter must be strictly below pi/4")
    return v


def classify(rays):
    """Return column rank and classes of proportional kernel coordinates."""
    v = _checked(rays)
    rows = [list(row) for row in zip(*v,strict=True)]
    pivots = []
    n = len(v)
    for j in range(n):
        i = len(pivots)
        k = next((k for k in range(i,len(rows)) if rows[k][j]),None)
        if k is None:
            continue
        rows[i],rows[k] = rows[k],rows[i]
        rows[i] = [x/rows[i][j] for x in rows[i]]
        for k,row in enumerate(rows):
            if k!=i:
                rows[k] = [x-row[j]*y for x,y in zip(row,rows[i])]
        pivots.append(j)
    free = [j for j in range(n) if j not in pivots]
    groups = {}
    for j in range(n):
        form = ([-rows[pivots.index(j)][f] for f in free] if j in pivots
                else [Fraction(j==f) for f in free])
        lead = next((x for x in form if x),Fraction(1))
        groups.setdefault(tuple(x/lead for x in form),[]).append(j)
    return len(pivots),list(groups.values())


def witness(rays,i,j):
    """Reflect ray i, fixing all other inner products except ij, or return None."""
    v = _checked(rays)
    if not 0<=i<j<len(v):
        raise ValueError("ordered pair required")
    basis = []
    def project_out(a,b):
        c = dot(a,b)/dot(b,b)
        return tuple(x-c*y for x,y in zip(a,b))
    def residual(a):
        for b in basis:
            a = project_out(a,b)
        return a
    for k,row in enumerate(v):
        if k not in (i,j):
            a = residual(row)
            if any(a):
                basis.append(a)
    a,b = residual(v[i]),residual(v[j])
    if not any(a) or not any(b):
        return None
    normal = a if dot(a,b) else tuple(x+y for x,y in zip(a,b))
    v[i] = tuple(2*x-y for x,y in zip(project_out(v[i],normal),v[i]))
    return v
