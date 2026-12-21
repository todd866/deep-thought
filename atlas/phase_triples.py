"""Exact integer example for PhaseTriples.lean, with rates in units of 10^-d."""
from itertools import combinations


def build(d):
    count = 2*d*d
    k = len(str(count+1))+2
    scale = 10**d
    step = 10**max(0, d-k)
    rates = []
    for i in range(d):
        base = scale//10 + (scale//10**(i+1) if i else 0)
        if i < k:
            rates.append(base)
            continue
        targets = {2*(2*x-y) for x in rates for y in rates}
        targets.update(x+y for x in rates for y in rates)
        candidates = (base+j*step for j in range(count+1))
        rates.append(next(z for z in candidates
                          if all(abs(2*z-t) >= step for t in targets)))
    assert all(scale <= 10*x and 100*x <= 12*scale for x in rates)
    gap = min(abs(x-y) for x,y in combinations(rates, 2))
    triple = min(abs(x+y-2*z) for x,y in combinations(rates, 2)
                 for z in rates if z != x and z != y)
    assert 2*min(gap, triple)*10**k >= scale
    for i,x in enumerate(rates):
        # Each digit first becomes visible once all previous digits match.
        assert x % 10**(d-i) == 10**(d-i-1)
    return rates, gap, triple


if __name__ == "__main__":
    for d in (6, 12, 30):
        rates, gap, triple = build(d)
        if d == 6:
            scale = 10**d
            assert next(n for n in range(1, scale+1)
                        if all(min(n*x % scale, -n*x % scale) < scale//10
                               for x in rates)) == scale
        print(d, gap, triple, rates if d == 6 else "")
