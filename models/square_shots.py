"""Fixed planar lines with fresh independent Bernoulli trials per selected pair."""
from dataclasses import dataclass
from math import ceil, log
from models.square_batch import batched
from models.square_gram_readout import from_scores, payoff


@dataclass(frozen=True)
class Plan:
    method: str
    max_pairs: int
    repetitions: int
    tolerance: float

    @property
    def budget(self):
        return self.max_pairs*self.repetitions


def plans(n,delta,rounds,failure=1/3):
    """Conservative trial caps, ordered from smallest to largest."""
    if (not isinstance(n,int) or n<3 or rounds not in (1,2,3)
            or not 0<delta<.01 or not 0<failure<1):
        raise ValueError("need n>=3, 1-3 batches, 0<delta<.01, 0<failure<1")
    all_pairs = n*(n-1)//2
    choices = []
    def add(name,cap,tol):
        cap = min(cap,all_pairs)
        reps = ceil((log(2*cap)-log(failure))/(2*tol**2))
        choices.append(Plan(name,cap,reps,tol))
    add("complete",all_pairs,delta)
    if rounds>=2:
        w = round(n**(1/3))
        k = (n+w-1)//w
        add("blocks",2*n+n*(w-1)//2+4*k*k,delta/140)
        add("gram",2*n-3,delta**2/3)
    if rounds>=3:
        add("endpoint",4*n-3,delta/140)
    return sorted(choices,key=lambda p:p.budget)


def estimate(n,delta,rounds,wins,failure=1/3,method=None):
    """wins(edges,repetitions) returns one integer success count per edge."""
    choices = plans(n,delta,rounds,failure)
    plan = next((p for p in choices if method is None or p.method==method),None)
    if plan is None:
        raise ValueError("method unavailable at this batch count")
    m = plan.repetitions
    def sample(edges):
        counts = wins(edges,m)
        if any(type(counts[e]) is not int or not 0<=counts[e]<=m for e in edges):
            raise ValueError("invalid trial count")
        return {e:counts[e]/m for e in edges}

    if plan.method=="complete":
        data = sample(tuple((i,j) for i in range(n) for j in range(i+1,n)))
        return lambda i,j: payoff(1.) if i==j else data[min(i,j),max(i,j)]
    if plan.method=="gram":
        from models.square_gram_readout import dot
        data = sample(tuple((0,i) for i in range(1,n)))
        p = min(range(1,n),key=lambda i:abs(dot(data[0,i])))
        data.update(sample(tuple((min(i,p),max(i,p)) for i in range(1,n) if i!=p)))
        _,entry = from_scores(n,lambda i,j:data[i,j],plan.tolerance)
        return lambda i,j: payoff(entry(i,j))
    return batched(n,sample,plan.tolerance,2 if plan.method=="blocks" else 3)
