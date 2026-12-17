"""Two-batch simultaneous recovery from fresh independent trial means.

Batch one consists of a precise row zero and independent sampled columns.
Batch two consists of precise rows and a separate coarse sign table. A column
includes a fresh value for every other vertex, even for repeated columns.
"""
from dataclasses import dataclass
from math import acos, ceil, log, pi, sqrt
from models.square_harmonics import pair
from models.square_one_batch import _radius, _read
from models.square_gram_readout import dot, from_scores, payoff


def design(n,delta,rng):
    if n<3 or not 0<delta<=pi/384:
        raise ValueError("need n>=3 and 0<delta<=pi/384")
    eta = delta/10000
    precise = ceil(log(800*n)/(2*eta**2))
    coarse = ceil(513*log(2)/(2*eta**2))
    columns = tuple(rng.randrange(n) for _ in range(ceil(4096*n**(1/3))))
    return eta,precise,coarse,columns


@dataclass(frozen=True)
class Allocation:
    eta: float
    precise: int
    coarse: int
    columns: int
    screening: int
    refinement: int
    small_limit: float
    sign_budget: float


def allocation(n,delta):
    """Trial counts per entry. A zero screening count uses the high-precision proof."""
    if n<3 or not 0<delta<=pi/384:
        raise ValueError("need n>=3 and 0<delta<=pi/384")
    eta = delta/10000
    precise = ceil(log(800*n)/(2*eta**2))
    coarse = ceil(513*log(2)/(2*eta**2))
    h = n*delta**6
    if h<=1:
        return Allocation(eta,precise,coarse,ceil(4096*n**(1/3)),0,0,0,n**(4/3))
    L = log(2+h)
    return Allocation(eta,precise,coarse,ceil(4096*L/delta**2),
                      ceil(16*L/eta**4),ceil(log(800*n)/(2*eta**4)),
                      n*delta**2,n*(1/delta**2+log(n)))


def _perpendicular(f):
    # Invert f(pi/2-r) on the short far arc.
    return 2*acos(max(0.,min(1.,(f-.5)*4*sqrt(2)-1)))


@dataclass
class Second:
    pivot: int
    near: tuple
    far: tuple
    endpoint: int
    origin: int
    anchors: tuple

    def refinement_edges(self):
        return {(0,i) for i in self.far} if self.origin==0 else set()

    def precise_edges(self,n):
        return {tuple(sorted((i,j))) for i,group in (
            (self.pivot,range(1,n)),(self.endpoint,self.near),(self.origin,self.far if self.origin else ()))
            for j in group if i!=j}

    def sign_edges(self):
        return {tuple(sorted((a,j))) for a in self.anchors for j in self.far if a!=j}


def select(n,reference,columns,rng,*,budget=None,screen=None):
    """columns yields (label, row_of_raw_means_indexed_by_vertex) with repeats."""
    c = [1.]+[dot(reference[0,i]) for i in range(1,n)]
    pivot = min(range(1,n),key=lambda i:abs(c[i]))
    if abs(c[pivot])<=.95:
        return Second(pivot,(),(),0,0,())
    near = tuple(i for i in range(n) if c[i]>0)
    far = tuple(i for i in range(n) if c[i]<0)
    end = max(near,key=lambda i:_radius(_read(reference,0,i)))
    k = len(far)
    if not k:
        return Second(pivot,near,(),end,0,())
    cap = min(k,ceil((budget.sign_budget if budget else n**(4/3))/k))
    if budget and k<=budget.small_limit:
        if screen is None:
            raise ValueError("independent first batch screening scores required")
        anchors = tuple(sorted(far,key=lambda i:screen[0,i])[:cap])
        return Second(pivot,near,far,end,0,anchors)
    b = rng.choice(far)
    anchors = far
    if cap<k:
        comparisons = {i:[] for i in far}
        count = 0
        for j,row in columns:
            count += 1
            if j not in comparisons:
                continue
            base = 0. if j==b else _radius(row[b])
            for i in far:
                d = 0. if j==i else _radius(row[i])
                comparisons[i].append(abs(d-base))
        rank = max(1,ceil(count*k/(64*n)))
        def score(i):
            vals = comparisons[i]
            return sorted(vals,reverse=True)[rank-1] if len(vals)>=rank else 0.
        anchors = tuple(sorted(far,key=score,reverse=True)[:cap])
    return Second(pivot,near,far,end,b,anchors)


def decode(n,eta,reference,plan,precise,signs,*,refined=None):
    """All means have already been acquired. No further queries are made."""
    def read(i,j):
        return _read(reference if min(i,j)==0 else precise,i,j)
    if not plan.near:
        from models.square_endpoint import predict
        return predict(n,read,eta)
    _,gram = from_scores(n,read,eta)
    a = {i:_radius(read(plan.endpoint,i)) for i in plan.near}
    if plan.far and not plan.origin:
        if refined is None:
            raise ValueError("independent second batch refinement scores required")
        r = {i:_perpendicular(refined[0,i]) for i in plan.far}
    else:
        r = {i:_radius(read(plan.origin,i)) for i in plan.far}
    cutoff = 4000*eta
    chosen = [i for i in plan.anchors if r[i]>cutoff]
    b = {}
    def orient(i,voters):
        vote = 0
        for j in voters:
            f = _read(signs,i,j)
            vote += 1 if abs(f-pair(r[i]-b[j]))<=abs(f-pair(-r[i]-b[j])) else -1
        return r[i] if vote>=0 else -r[i]
    for i in chosen:
        b[i] = orient(i,b)
    for i in plan.far:
        if i not in b:
            b[i] = orient(i,chosen) if r[i]>3*cutoff else 0.
    def estimate(i,j):
        if i in a and j in a:
            return pair(a[i]-a[j])
        if i in b and j in b:
            return pair(b[i]-b[j])
        return payoff(gram(i,j))
    return estimate
