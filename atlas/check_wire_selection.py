"""Exact finite checks for WireSelection. Python 3.10+, standard library."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

H, B = 10**9, 10240
addresses = range(8)
par = [i.bit_count() & 1 for i in addresses]


def signals():
    # Neighbouring pair flips and a thermal kick, each invertible on the inputs.
    for d in (0, 1):
        full = set()
        for x, a, b in product(addresses, range(2), range(2)):
            y = x ^ (3*a) ^ (6*b) ^ d
            assert par[x] ^ par[y] == d
            full.add(8*x+y)
        assert len(full) == 32
        for i in range(6):
            assert len({w & ~(1 << i) for w in full}) == 32


def level(f):
    return abs(2-sum(f[i] for i in addresses if par[i]))


def rows():
    # A uniform full permutation induces a uniform balanced row.
    observed = lost = tilted = cheap = weight = 0
    for plus in combinations(addresses, 4):
        f = tuple(int(i in plus) for i in addresses)
        l = level(f)
        moves = [0, 0, 0]
        total = sum((3 if par[x] == par[y] else 1)*(f[x] == f[y])
                    for x, y in product(addresses, repeat=2))
        assert Q(total, 128) == Q(1, 2) + Q(l*l, 16)
        for i, j in combinations(addresses, 2):
            t = list(addresses)
            t[i], t[j] = j, i
            g = tuple(f[t[x]] for x in addresses)
            r = level(g)
            moves[1+r-l] += 1
            law = [0, 0, 0]
            for x, y in product(addresses, repeat=2):
                u, v = t[x], t[y]
                a, b = int(f[x] == f[y]), int(g[x] == g[y])
                assert (g[u] == g[v]) == a and (f[u] == f[v]) == b
                assert t[u] == x and t[v] == y
                before = int(par[x] == par[y])
                after = int(par[u] == par[v]) if b >= a else before
                w = 3**before
                law[1+b-a] += w
                weight += w
                lost += w*(before-after)
                if (r if b >= a else l) == 2:
                    observed += w
                    tilted += 3**after
                    cheap += w*int(before <= after)
            assert sum(law) == 128
            if l != r:
                direction = 1 if r > l else -1
                expected = (7, 5, 20) if min(l, r) == 0 else (9, 3, 20)
                assert (law[1+direction], law[1-direction], law[1]) == tuple(4*j for j in expected)
        assert moves[2] == [8, 1, 0][l] and moves[0] == [0, 9, 16][l]
    assert weight == 70*28*128 and 35*tilted == weight
    assert 35*observed > weight and cheap <= tilted and lost > 0
    print('one vote, hit / tilted hit / mean loss', *(Q(x, weight) for x in (observed, tilted, lost)))
    print('All 70 balanced rows, 28 proposed switches and 64 ordered probe pairs checked.')


def exact_exit(m):
    # Choose k nonzero votes, then j positive ones (ties count against stability).
    total = 0
    for k in range(m+1):
        bad = sum(comb(k, j)*3**j for j in range(k//2+1))
        total += comb(m, k)*20**(m-k)*3**k*bad
    return Q(4*total, 7*32**m)


def panel():
    # Polynomial coefficients count votes in the direction of the better score.
    row, smallest = [1], Q(1)
    for m in range(1, 740):
        row = [3*a+20*b+9*c for a, b, c in zip(row+[0, 0], [0]+row+[0], [0, 0]+row)]
        q = Q(4*sum(row[:m+1]), 7*32**m)
        if m in (738, 739):
            assert q == exact_exit(m)
            print('m', m, 'exit per encounter', float(q))
        if m < 739:
            smallest = min(smallest, q)
    assert smallest > Q(1012, 10**21) and q < Q(9613, 10**22)
    q0 = Q(1012, 10**21)
    lower = H*q0 - comb(H, 2)*q0*q0
    assert Q(191, 192)**739 < Q(1, 8)
    assert 8*Q(7, 8)**2/28**2 == Q(1, 128)
    fail = [Q(127, 128)**(B//2), (B+H)*q, 8*H*Q(27, 28)**2048,
            H*Q(4, 3)**4*Q(31, 32)**(8*739)]
    assert lower > Q(1, H) and sum(fail) < Q(962, 10**12)
    print('budget terms', *(float(t) for t in fail))
    print('lower for all m <= 738', float(lower), 'joint upper at 739', float(sum(fail)))


def general():
    for k in range(3, 12):
        n, r = 2**k, 2**(k-2)
        d = comb(n, 2)
        s = Q(4*(n-2), n*n)
        jumps = [Q(0)] + [32*j+Q(4*d, (r-j+1)**2) for j in range(1, r+1)]
        assert sum(jumps) < 6*n*n
        for j in range(r):
            x = Q(j, r)
            assert s*Q(2*j+1, 4*r-2) == Q((j+1)**2-j**2, 4*r*r)
            if j:
                assert Q(2*j-1, 4*r-2) >= x/4
            if x <= Q(1, 8):
                assert Q((r-j)**2, 2*d) >= Q(1, 32)
                assert (jumps[j+1]-jumps[j])/32 >= 1
            else:
                a = Q((r-j)**2, 2*d)
                b = Q((r+j)**2, 2*n*n*d)
                assert 4*b <= a and a*jumps[j+1]-b*jumps[j] >= 1
    print('General-bound arithmetic sampled at widths 3 through 11.')


if __name__ == '__main__':
    signals()
    rows()
    panel()
    general()
