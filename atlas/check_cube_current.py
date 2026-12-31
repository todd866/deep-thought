"""Exact finite checks for CubeCurrent. Only Python 3.10+ standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb

H = 10**9
B = 5120
edges = [(i, i ^ flip) for i in range(8) for flip in (1, 2, 4)]
par = lambda i: i.bit_count() % 2


def prepare():
    # 0 is the favourable sign. A negative hot current is counted as a backstep.
    def heat(b, h, c):
        return (1-b, c, h) if (b, h, c) in ((1, 1, 0), (0, 0, 1)) else (b, h, c)

    law = Counter()
    for b, h, c, k, l, use in product((0, 1), repeat=6):
        mass = Q(1, 2)
        for bit, p in zip((h, c, k, l, use), (Q(2, 5), Q(1, 15), Q(2, 5), Q(1, 15), Q(75, 88))):
            mass *= p if bit else 1-p
        y, a, d = heat(b, h, c)
        z, e, f = heat(y, k, l) if use else (y, k, l)
        assert (heat(z, e, f) if use else (z, e, f)) == (y, k, l)
        assert heat(y, a, d) == (b, h, c)
        assert h+c+k+l == a+d+e+f
        j = h+k-a-e
        assert j == b-z
        law[z, j] += mass
    assert sum(law.values()) == 1
    assert sum(p for (z, _), p in law.items() if z) == Q(1, 4)
    assert sum(j*p for (_, j), p in law.items()) == Q(1, 4)
    assert sum(Q(3, 4)**j*p for (_, j), p in law.items()) <= Q(31, 32)
    print("joint law (output bit, hot-to-cold transfer)", dict(law))


def put(d, x, v):
    def reencode(w):
        return w ^ (1-d)
    return reencode(v), reencode(x)


def signal():
    for d, x, v in product(range(2), range(16), range(16)):
        a, b = put(d, x, v)
        assert put(d, a, b) == (x, v)
        assert par(a) == 1 ^ d ^ par(v)
        assert par(a ^ 1) == 1 ^ par(a)
    for missing in range(4):
        for val in (0, 1):
            obs = Counter(i & ~(1 << missing) for i in range(16) if par(i) == val)
            assert len(obs) == 8 and set(obs.values()) == {1}
    # Store the majority and all XOR differences from the first vote.
    for m in range(1, 12, 2):
        for seq in product((0, 1), repeat=m):
            diffs = [x ^ seq[0] for x in seq]
            maj = int(sum(seq) > m//2)
            first = maj ^ int(sum(diffs) > m//2)
            assert tuple(first ^ x for x in diffs) == seq


def dual():
    t = (0, 28, 36, 40)
    for i, j in permutations(range(8), 2):
        next_times = []
        for target, donor in edges:
            a, b = (donor if u == target else u for u in (i, j))
            next_times.append(t[(a ^ b).bit_count()])
        assert len(next_times)+sum(next_times) == len(edges)*t[(i ^ j).bit_count()]
    for row, (i, j), e in product(range(256), edges, (0, 1)):
        y = (row >> j) & 1
        x = 1 ^ y ^ e
        assert x ^ par(i) == y ^ par(j) ^ e
        assert 1 ^ (1 ^ y) ^ e == 1 ^ x
    print("56 pair equations, 12288 signed copy transitions")


def drive(row, state, inverse=False):
    x, u = state
    if inverse:
        a = (x & 1) ^ ((row >> (x >> 1)) & 1)
        return (x >> 1) + 8*a, u ^ a
    a, tail = divmod(x, 8)
    return 2*tail + (a ^ ((row >> tail) & 1)), u ^ a


def clocks():
    valid, stable = set(), set()
    for row in range(256):
        if all(((row >> a) ^ (row >> b)) & 1 for a, b in edges):
            stable.add(row)
        good = True
        errors = 0
        bad = (row ^ 150).bit_count()
        gap = Q(min(bad, 8-bad), 8)
        for state in product(range(16), (0, 1)):
            z = state
            assert drive(row, drive(row, z), True) == z
            assert drive(row, drive(row, z, True)) == z
            for _ in range(5):
                z = drive(row, z)
            errors += (z[0] ^ state[0]) >> 3
            if z[0] != state[0]:
                good = False
        eps = Q(errors, 32)
        assert 2*gap*(1-gap) <= 3*eps and eps <= 2*gap
        if good:
            valid.add(row)
    assert valid == stable == {105, 150}
    for c in range(2):
        unsheared = sum((c ^ par(i)) << i for i in range(8))
        sheared = sum((c ^ par(i ^ (i >> 2))) << i for i in range(8))
        words = set()
        for state in product(range(16), (0, 1)):
            z = w = state
            seq = 0
            for _ in range(5):
                seq = 2*seq + (z[0] >> 3)
                z, w = drive(unsheared, z), drive(sheared, w)
            assert z == (state[0], state[1] ^ c)
            assert w[0] >> 3 == par(state[0] >> 1)
            words.add(seq)
        assert len(words) == 16 and all(par(a) == c for a in words)
        for omit in range(5):
            assert len({x & ~(1 << omit) for x in words}) == 16
    count = sum(sum(par(j) << i for i, j in enumerate(p)) in valid for p in permutations(range(8)))
    assert count == 1152 and count*35 == 40320
    print("five-step tables", sorted(valid), "compatible addressings", count, "of 40320")


def tails():
    # Independent methods: direct binomial tail, exact count by polynomial update,
    # and the change from adding two voters at a time.
    row = [1]
    prev = None
    bounds = {}
    for n in range(1, 402):
        row = [3*a+b for a, b in zip(row+[0], [0]+row)]
        if n % 2 == 0:
            continue
        p = Q(sum(row[n//2+1:]), 4**n)
        assert p == Q(sum(comb(n, j)*3**(n-j) for j in range(n//2+1, n+1)), 4**n)
        if prev is not None:
            k = n//2
            assert prev-p == comb(2*k-1, k)*Q(3, 16)**k/2
        prev = p
        if n in (265, 267, 401):
            if n == 265:
                assert Q(1168, 10**21) < p < Q(1, H)
            if n == 267:
                assert p < Q(873, 10**21)
            # Bound failure for H completed post-formation contacts.
            lower = H*p-comb(H, 2)*p*p
            extras = [Q(7, 2**64), 32*(H+B)*Q(15, 16)**1280,
                      (H+B)*Q(4, 3)**4*Q(31, 32)**(8*n)]
            upper = (H+B)*p+sum(extras)
            bounds[n] = lower, upper
            print(n, "vote error", float(p), "risk within", float(lower), float(upper))
    assert bounds[265][0] > Q(1, 10**9) > bounds[267][1]
    assert bounds[401][1] < Q(4, 10**18)
    assert Q(3**200, 2**401)*(H+B) + sum(extras) < Q(6, 10**17)
    print("smallest odd panel for joint failure < 1e-9 is 267")


if __name__ == "__main__":
    prepare()
    signal()
    dual()
    clocks()
    tails()
