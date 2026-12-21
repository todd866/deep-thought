"""Count observations directly without using endpoint cancellation."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as F


def check(n,m,phase):
    size = n*(m+1)-1
    free = [i for i in range(size+1) if i%n != phase]
    subsets = list(combinations(range(size), n-1))
    counts = [Counter() for _ in subsets]
    unique = 0
    for word in product(range(2), repeat=len(free)):
        x = [0]*(size+1)
        for j,v in zip(free,word):
            x[j] = v
        y = [u^v for u,v in zip(x,x[1:])]
        for s,c in zip(subsets,counts):
            c[tuple(y[i] for i in s)] += 1
        valid = [r for r in range(n)
                 if all(sum(y[i:i+n])%2 == 0 for i in range(r,r+m*n,n))]
        assert phase in valid
        unique += len(valid)==1
    for c in counts:
        assert len(c) == 2**(n-1) and len(set(c.values())) == 1
    assert F(unique,2**len(free)) == (1-F(1,2**m))**(n-1)
    return 2**len(free)


if __name__ == "__main__":
    print(sum(check(n,m,r) for n in range(2,5) for m in (1,2,3)
              for r in range(n)), "histories verified")
    for n,m in ((4,8),(1000,17)):
        print(n,m,n*(m+1)-1,float((1-F(1,2**m))**(n-1)))
