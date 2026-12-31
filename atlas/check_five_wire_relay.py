"""Five-wire relay. Exact finite audit with Python 3.10 or later."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, lcm

BITS, A = range(4), range(16)
SYM = [sum(1 << i for i in A if (i & s).bit_count() % 2) for s in A]
PROPOSE = list(combinations(A, 2))
C, P = (16, 0, 0, 0), (0, 0, 0, 16)
GAP, LEVELS = Q(1, 500), 10**10
BATCH, H, BURN = 32_000_000, 10**9, 2 * 40 * 2000


def law(a):
    # Invert the Walsh coefficients, then check the geometric renewal equation.
    eig = [Q(100, 2**w * (100 + w + a*w*(4-w))) for w in range(5)]
    prob = [sum((-1)**((s & d).bit_count()) * eig[s.bit_count()] for s in A)/16
            for d in A]
    assert sum(prob) == 1 and min(prob) > 0
    moves = [(1 << i, 1) for i in BITS] + [((1 << i) | (1 << j), a)
                                          for i, j in combinations(BITS, 2)]
    for d in A:
        init = Q(3**(4-d.bit_count()), 4**4)
        continuation = sum(rate*(prob[d] + prob[d ^ flip])/2 for flip, rate in moves)
        assert (104+6*a)*prob[d] == 100*init + continuation
    return eig, prob


def selectors():
    words = [[x | (((x.bit_count()+b) % 2) << 4) for x in A] for b in range(2)]
    counts = [tuple(sum(x.bit_count() == j for x in seq) for j in range(6))
              for seq in words]
    assert counts == [(1, 0, 10, 0, 5, 0), (0, 5, 0, 10, 0, 1)]
    for i in range(5):
        assert sorted(x & ~(1 << i) for x in words[0]) == sorted(
            x & ~(1 << i) for x in words[1])
    moments = [[sum(Q(j, 5)**r * n for j, n in enumerate(c))/16 for r in range(6)]
               for c in counts]
    assert moments[0][:5] == moments[1][:5]
    assert moments[1][5] - moments[0][5] == Q(3, 1250)
    return counts


def catalogue():
    rows = {}
    for plus in combinations(A, 8):
        f = sum(1 << i for i in plus)
        p = [0]*4
        for s in range(1, 16):
            z = 16 - 2*(f ^ SYM[s]).bit_count()
            assert z % 4 == 0
            p[s.bit_count()-1] += (z//4)**2
        assert sum(p) == 16
        rows[f] = tuple(p)
    assert len(rows) == comb(16, 8)
    assert {f for f, p in rows.items() if p == P} == {SYM[15], 65535 ^ SYM[15]}
    assert {f for f, p in rows.items() if p == C} == {
        SYM[1 << i] ^ b for i in BITS for b in (0, 65535)}
    return rows


def scores(rows):
    endpoints = []
    for rate in (125, 2500):
        eig, prob = law(rate)
        den = lcm(*(p.denominator for p in prob))
        mass = [int(den*x) for x in prob]
        assert sum(mass) == den
        tables = {p: sum(z*v for z, v in zip(p, eig[1:]))/16 for p in set(rows.values())}
        # Directly average products over all addresses and displacements.
        for f, p in rows.items():
            total = sum(mass[d] * (1-2*(((f >> x) ^ (f >> (x ^ d))) & 1))
                        for x in A for d in A)
            assert Q(total, 16*den) == tables[p]
        endpoints.append(tables)
    lo, hi = endpoints
    assert lo[C] > lo[P] and hi[C] < hi[P]
    assert (lo[C], hi[C], lo[P], hi[P]) == (Q(25,238), Q(50,7601), Q(25,416), Q(25,416))
    assert all(lo[p]+hi[p] < lo[P]+hi[P] for p in lo if p != P)
    return [{p: ((5-j)*lo[p]+j*hi[p])/5 for p in lo} for j in range(6)]


def neighbourhoods(rows):
    # Include all 120 proposals, including holds. Equal scores need not
    # imply identical transition laws, so retain every neighbour histogram.
    types = defaultdict(set)
    for f, p in rows.items():
        hist = Counter()
        for x, y in PROPOSE:
            g = f
            if ((f >> x) ^ (f >> y)) & 1:
                g ^= (1 << x) | (1 << y)
            hist[rows[g]] += 1
            if p in (C, P) and g != f:
                assert rows[g] != p
        assert sum(hist.values()) == 120
        types[p].add(tuple(sorted(hist.items())))
    assert len(types) == 37 and sum(map(len, types.values())) == 56
    return types


def barriers(types, tables):
    # Check the extremal neighbours and both endpoint escape routes.
    for current, best, multiplicity, escape in [
            (P, (3, 3, 1, 9), 32, 0), (C, (11, 3, 1, 1), 24, 5)]:
        assert len(types[current]) == 1
        hist = dict(next(iter(types[current])))
        assert hist[best] == multiplicity and hist[current] == 56
        for j, score in enumerate(tables):
            gain = max(score[q] - score[current] for q in hist if q != current)
            assert gain == score[best] - score[current]
            assert (gain > GAP if j == escape else gain < -GAP)
        # Raw six-bit shift history as a control. A 1 or 5 cannot open either exit.
        for j in range(7):
            a, b = tables[0], tables[5]
            gain = ((6-j)*(a[best]-a[current])+j*(b[best]-b[current]))/6
            assert (gain > 0) == (j == (0 if current == P else 6))


def certificate(types, tables, weights, goal):
    # Count forced and possible changes, leaving small gaps adversarial.
    assert sum(weights) == 16
    options = {}
    for p, variants in types.items():
        options[p] = []
        for hist in variants:
            terms = []
            for q, multiplicity in hist:
                forced, possible = 0, 0
                for w, S in zip(weights, tables):
                    gap = S[q] - S[p]
                    if p == goal and p != q and w:
                        assert gap <= -GAP
                    forced += w*int(gap >= GAP)
                    possible += w*int(gap > -GAP)
                terms.append((q, multiplicity*forced, multiplicity*possible))
            options[p].append(terms)
    value = {p: LEVELS*int(p == goal) for p in types}
    for _ in range(2000):
        old = value
        value = {
            p: old[p] + min(
                sum((lo if old[q] >= old[p] else hi)*(old[q]-old[p])
                    for q, lo, hi in terms) for terms in variants) // 1920
            for p, variants in options.items()}
        assert value[goal] == LEVELS and all(old[p] <= value[p] <= LEVELS for p in value)
    assert 2*min(value.values()) >= LEVELS
    return min(value.values())


def periods():
    expected = {
        15: [{1: 2, 3: 6, 6: 24}, {2: 2, 6: 30}],
        1: [{1: 1, 3: 3, 7: 7, 21: 21}]*2,
        2: [{1: 1, 31: 31}]*2}
    for s, b in product([15, 1, 2, 4, 8], range(2)):
        step = [(2*x % 32) + ((x >> 4) ^ ((s & x).bit_count() % 2) ^ b)
                for x in range(32)]
        assert sorted(step) == list(range(32))
        counts = Counter()
        for x in range(32):
            y, payload = x, 0
            for i in range(1, 33):
                payload ^= y >> 4
                y = step[y]
                if y == x:
                    counts[i] += 1
                    if s == 15:
                        assert (payload*(6//i)) % 2 == b
                    break
        assert counts == expected[{8: 1, 4: 2}.get(s, s)][b]


def bounds():
    z = Q(249, 250)
    assert 1 + (Q(1, 4)*(1-z)**2 - GAP/2*(1-z*z))/(2*z) == 1-Q(1, 500000)
    assert BATCH * GAP**2/2 == 64 and Q(8, 3)**64 > 2**90
    assert Q(31, 32)**32 < Q(1, 2) and Q(4, 3)**30 < 2**32 and 4*BATCH >= 4096
    assert Q(15004, 15104)**128 < Q(1, 2) and 128*128 == 16384
    total = (2*Q(1, 2**40) + 2*(BURN+H)*(Q(1, 2**90)+Q(BATCH, 2**128)) +
             2*H*Q(1, 2**96) + 32*H*Q(113, 120)**1024)
    assert total < Q(2, 10**12)
    print('joint failure upper bound', float(total))


if __name__ == '__main__':
    even, odd = selectors()
    rows = catalogue()
    tables = scores(rows)
    types = neighbourhoods(rows)
    barriers(types, tables)
    print('checked', len(rows), 'rows x', len(PROPOSE), 'proposals,',
          len(types), 'profiles and', sum(map(len, types.values())), 'neighbourhood types')
    for label, weights, goal in [('sender', (0, 0, 0, 0, 0, 16), P),
                                  ('even', even, C), ('odd', odd, P)]:
        print(label, '2000-step lower bound', certificate(types, tables, weights, goal),
              '/', LEVELS)
    periods()
    bounds()
