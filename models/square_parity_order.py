"""Exact parity bounds from matching every marginal through a given order."""
from fractions import Fraction as F
from math import comb


def certificate(order, tail, n=64, p=F(1,100)):
    """Construct a count law and matching polynomial witness. Fail if invalid."""
    if not 1 <= order <= n or not isinstance(p,F) or not 0 <= p <= 1:
        raise ValueError("need a valid order and rational rate")
    nodes = [*range(order), n if tail else order]
    moments = [comb(n,j)*p**j for j in range(order+1)]
    weights = {}
    for j in reversed(range(order+1)):
        residual = moments[j]-sum(comb(k,j)*v for k,v in weights.items())
        weights[nodes[j]] = residual/comb(nodes[j],j)
    if min(weights.values())<0:
        raise ValueError("candidate count law is infeasible")

    coeff = []
    def polynomial(k):
        return sum(comb(k,j)*v for j,v in enumerate(coeff))
    for j,k in enumerate(nodes):
        coeff.append(F(k%2-polynomial(k),comb(k,j)))
    sign = (-1)**(order+int(tail)+1)
    if any(sign*(polynomial(k)-k%2)<0 for k in range(n+1)):
        raise ValueError("polynomial fails to bound parity")
    if any(v and polynomial(k)!=k%2 for k,v in weights.items()):
        raise ValueError("not tight on the candidate support")
    if any(sum(v*comb(k,j) for k,v in weights.items())!=target
           for j,target in enumerate(moments)):
        raise ValueError("candidate fails moment matching")
    q = sum(v for k,v in weights.items() if k%2)
    if q != sum(a*b for a,b in zip(coeff,moments)):
        raise ValueError("primal and dual disagree")
    return sign,q,weights


def accuracy(order):
    ends = dict(certificate(order,t)[:2] for t in (False,True))
    lo,hi = ends[-1],ends[1]
    return max(F(1,2),lo,1-hi),max(hi,1-lo)


if __name__ == '__main__':
    for r in range(1,11):
        print(r,*(float(x) for x in accuracy(r)))
