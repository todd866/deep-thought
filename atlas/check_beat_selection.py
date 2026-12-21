"""Exhaustively compare local height costs and optimal marker layouts."""
from itertools import product
from math import comb


def layouts(n):
    for flags in product((0,1),repeat=n-1):
        pins = [0]+[i for i,b in enumerate(flags,1) if b]+[n]
        gaps = tuple(b-a for a,b in zip(pins,pins[1:]))
        h = energy = 0
        for pin in (1,)+flags:
            h = 0 if pin else h+1
            energy += 2*h+1
        assert energy == sum(x*x for x in gaps)
        yield gaps, energy


if __name__ == "__main__":
    count = 0
    for n in range(1,16):
        for gaps,ramp in layouts(n):
            for k in range(1,7):
                for c in (k*k,k*(k+1)):
                    slack = k*(ramp+c*len(gaps))-(k*k+c)*n
                    assert slack >= 0
                    assert (slack==0) == all(g==k or (c==k*(k+1) and g==k+1) for g in gaps)
                    count += 1
    print(count, "layout and cost comparisons passed")
    for k in (2,3,4):
        n = 3*(2*k+1)
        number = sum(comb(j,n-k*j) for j in range(1,n+1) if 0<=n-k*j<=j)
        print(k,n,number,"optimal rooted layouts including eight pair encodings")
