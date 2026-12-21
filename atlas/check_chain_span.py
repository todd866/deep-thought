"""Independent finite-window checks for the one-sided XOR chain."""
from itertools import combinations
from math import comb


def run(x, m):
    for _ in range(m):
        x ^= x >> 1
    return x


def check(m, d):
    n = m + d
    mask = (1 << d) - 1
    coeff = [int(run(x, m) & mask == mask) for x in range(1 << n)]
    for i in range(n):
        for x in range(1 << n):
            if x & (1 << i):
                coeff[x] ^= coeff[x ^ (1 << i)]
    terms = [x for x, c in enumerate(coeff) if c]
    assert max(x.bit_count() for x in terms) == d
    support = 0
    for term in terms:
        support |= term
    offsets = [j for j in range(m + 1) if comb(m, j) % 2]
    assert support == sum(1 << i for i in {a+j for a in range(d) for j in offsets})


def kernel(n, m):
    return [x for x in range(1 << n) if run(x, m) % (1 << (n-m)) == 0]


def minimum(n, m):
    before, after = kernel(n, m), kernel(n, m+1)
    for k in range(1, n+1):
        for sites in combinations(range(n), k):
            mask = sum(1 << i for i in sites)
            # Each observable linear form annihilates the projected kernel.
            a, b = (len({x & mask for x in ker}) for ker in (before, after))
            # Two independent forms, at least one lost. Their product works.
            if 4*a <= 1 << k and a < b:
                return k
    return None


if __name__ == "__main__":
    for m in range(9):
        for d in range(1, 6):
            check(m, d)
    costs = [minimum(n, 4) for n in range(5, 10)]
    assert costs == [None, 4, 4, 4, 3]
    print("45 degree and support checks passed. Minimum sizes at widths 5–9", costs)
