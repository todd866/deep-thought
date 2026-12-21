"""Exact boundary fluxes and finite sublevel consistency checks."""
from collections import Counter
from fractions import Fraction as F


def grid(n):
    N = n*n
    row = [((1<<n)-1) << (i*n) for i in range(n)]
    col = [sum(1<<(i+n*j) for j in range(n)) for i in range(n)]
    full = (1<<N)-1
    def safe(x):
        return all(x&r != r or x==r for r in row+col)
    def energy(x):
        return ((x^(x>>1)) & (full^col[-1])).bit_count() + (x^(x>>n)).bit_count()
    costs = [energy(x) for x in range(1<<N)]
    region = {x for x,c in enumerate(costs) if c<=n and safe(x)}
    assert 0 in region and not any((x^full) in region for x in region)
    out = Counter()
    for x in region:
        for i in range(N):
            y = x ^ (1<<i)
            if y not in region:
                assert costs[y]>n
                out[costs[y]] += 1
    assert min(out) == n+1
    print(n, "region size", len(region), "exits", sorted(out.items()))
    for z in (F(1,10), F(1,100)):
        flux = sum(count*z**e for e,count in out.items())/N
        print(z, "flux", flux, "99% horizon", F(1,100)//flux)
    # Direct forward propagation with integer weights for 20 steps at z=1/10.
    scale = N*10**4
    mass = Counter({0:1})
    flux = sum(count*F(1,10)**e for e,count in out.items())/N
    for t in range(1,21):
        nxt = Counter()
        for x,c in mass.items():
            for i in range(N):
                y = x ^ (1<<i)
                accept = 10**(4-max(0,costs[y]-costs[x]))
                if y in region:
                    nxt[y] += c*accept
                nxt[x] += c*(10**4-accept)
        mass = nxt
        assert 1-t*flux <= F(sum(mass.values()),scale**t) <= 1


if __name__ == "__main__":
    grid(3)
    grid(4)
