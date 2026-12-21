"""Enumerate original phases, switch weights and a fresh environment."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log, prod


def experiment(a, b, flips):
    counts, local = Counter(), Counter()
    for s in product(range(2), repeat=4):
        g,h = s[0]^s[1],s[2]^s[3]
        weights = [cost*sum((1+8*(x==g))*(1+8*(x==t)) for x in (0,1))
                   for cost,t in [(b,h),(a,g)]]
        for errors in product(range(2), repeat=4):
            prob = prod(p if e else 1-p for p,e in zip(flips, errors))
            new = tuple(u^v for u,v in zip(s,errors))
            z = sum(new)%2
            for r,w in enumerate(weights):
                mass = prob*F(w,16*sum(weights))
                counts[r,z] += mass
                for j in range(4):
                    local[j,r,new[:j]+new[j+1:]] += mass
    assert sum(counts.values()) == 1
    for (j,r,t),v in local.items():
        assert 8*v == counts[r,0]+counts[r,1]
    hit = counts[0,0]+counts[1,1]
    delta = F(82*a,82*a+18*b)-F(a,a+b)
    assert 2*hit-1 == delta*prod(1-2*p for p in flips)
    assert counts[0,0]+counts[1,0] == F(1,2)
    gains = [log(a/b),log(82*a/(18*b))]
    best = max(0,sum(gains)/2)
    saved = sum(float(counts[1,z])*gains[z] for z in (0,1))-best
    return float(hit), saved


if __name__ == "__main__":
    for a,b in ((1,2),(2,3)):
        for p in (0,F(1,10),F(1,2),1):
            hit,saved = experiment(a,b,(p,0,0,0))
            print(a,b,p,round(hit,6),round(saved,6))
            if p == F(1,10):
                assert hit > .64 and (saved>0) == (a==1)
        experiment(a,b,(F(1,10),)*4)
