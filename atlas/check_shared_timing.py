"""Exact checks for shared timing. Only the presentation uses floats."""
from fractions import Fraction as Q
from itertools import product
from math import comb, log, sqrt


def prep(q):
    return q*(1-Q(2, 5)*Q(14, 15)) + (1-q)*Q(3, 5)*Q(1, 15)


def advance(A, B, W, P, b, r, d):
    """Newest cell first. Entries are bits, or formal GF(2) linear forms."""
    D = A.bit_length()
    x = P[D-1] if D else d
    for j, bit in enumerate([r] + W):
        if B >> j & 1:
            x ^= bit
    new = [d] + P
    for j in range(D):
        if A >> (D-1-j) & 1:
            new[j] ^= b
    return [r] + W[:-1], new[:D] + P[D:], x


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j not in basis:
                basis[j] = v
                break
            v ^= basis[j]
    return len(basis)


def filters(m):
    count = 0
    N = 2*m+3
    for A, B, replay in product(range(2**m), range(2**(m+1)), (False, True)):
        D = A.bit_length()
        match = (A == B == 0) if replay else (2*A == B)
        W = [1 << j for j in range(m)]
        P = [1 << (m+j) for j in range(m)]
        rows, expected, reader = [], [], []
        for t in range(N):
            b = 1 << (2*m+t)
            r = b << N if replay else b
            d = 1 << (2*m+2*N+t)
            W, P, x = advance(A, B, W, P, b, r, d)
            rows.append(x & ((1 << (2*m+2*N))-1))
            expected.append(x)
            out = 0
            for j in range(t, D):
                if A >> j & 1:
                    out ^= 1 << (j-t)
            reader.append(out)
        assert rank(reader) == D
        assert rank(rows) == (D if match else N)
        if match:
            assert expected[D:] == [1 << (2*m+2*N+t-D) for t in range(D, N)]
        count += 1
    return count


def undo_register(A, B, W1, P1, x, out, idle, replay):
    """Undo the shifts before the ladder, using their outgoing wires."""
    D = A.bit_length()
    r = W1[0]
    b, other = (idle, r) if replay else (r, idle)
    W = W1[1:] + [out]
    z = x
    for j, bit in enumerate([r] + W):
        if B >> j & 1:
            z ^= bit
    cells = [v ^ (b if A >> (D-1-j) & 1 else 0) for j, v in enumerate(P1[:D])] + [z]
    return W, cells[1:] + P1[D:], b, other, cells[0]


def check_register(m):
    n = 0
    for A, B in product(range(2**m), range(2**(m+1))):
        for bits in product(range(2), repeat=2*m+4):
            W, P = list(bits[:m]), list(bits[m:2*m])
            d, b, other, replay = bits[2*m:]
            r, idle = (other, b) if replay else (b, other)
            W1, P1, x = advance(A, B, W, P, b, r, d)
            got = undo_register(A, B, W1, P1, x, W[-1], idle, replay)
            assert got == (W, P, b, other, d)
            n += 1
    return n


def gcd_degree(a, b):
    # Polynomial remainder in binary coefficient representation.
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        a, b = b, a
    return a.bit_length()-1


def oscillator(m):
    """Compare every short-period fixed point count with the divisor formula."""
    n = m+1
    tested = 0
    for A in range(1 << m):
        P = (1 << n) | (A << 1) | 1
        steps = []
        for v in range(1 << n):
            w = v >> 1
            a = (v & 1) ^ ((A & w).bit_count() % 2)
            steps.append(w | (a << m))
        assert len(set(steps)) == len(steps)
        path = list(range(1 << n))
        for k in range(1, 17):
            path = [steps[y] for y in path]
            fixed = sum(j == y for j, y in enumerate(path))
            assert fixed == 1 << gcd_degree(P, (1 << k) | 1)
            tested += 1
    return tested


def reflection(t):
    """Sum over non-holds n, reflected height j and floor pushes k."""
    num = 0
    for n in range(t+1):
        for h in range(n % 2, n+1, 2):
            b = (n+h)//2
            paths = comb(n, b) - comb(n, b+1)
            for j in range(h+1):
                k = h-j
                num += (comb(t, n)*15**(t-n)*150**((n-h)//2)
                        * 10**j * 9**k * paths)
    return Q(num, 40**t)


def episode(m, L, replay=False):
    """Time averages from killed walks, retaining a common integer scale."""
    assert m >= 1 and L >= 1
    scale = 63*21**L
    E = [84*(26**(L+1)-21**(L+1))]
    for i in range(1, L+1):
        E.append(E[-1] + 48*21**i*(26**(L-i+1)-21**(L-i+1)))
    assert 80*E[0] == 80*scale + 26*E[1] + 42*E[0]
    for i in range(1, L+1):
        assert 47*E[i] == 80*scale + 26*E[min(i+1, L)] + 21*E[i-1]
    bad = 20*(1-Q(2, 3)**(L+1))
    M = 1 if replay else 2**m
    Z = (2*4**m - M)*bad
    active = starts = ingress = Q(0)
    row, warm, denom = [1], 0, 1
    for D in range(1 if replay else m+1):
        multiplicity = 2**max(D-1, 0)
        mature = Q(sum(v*e for v, e in zip(row, E)), scale*denom)
        total = mature + Q(warm, denom)
        assert total <= Q(E[0], scale)
        Z += multiplicity*total
        active += multiplicity*mature
        starts += Q(multiplicity*sum(row), denom)
        ingress += Q(multiplicity*sum(i*v for i, v in enumerate(row)), denom)
        if D <= min(10, L):
            assert Q(sum(row), denom) == reflection(D)
        nxt = [0]*min(L+1, len(row)+1)
        for j, v in enumerate(row):
            nxt[min(j+1, L)] += 10*v
            nxt[j] += 15*v
            nxt[max(j-1, 0)] += (15 if j else 9)*v
        warm = 40*(warm+sum(row))
        row, denom = nxt, 40*denom
    f = active/Z
    nonempty = f - Q(E[0], scale)/Z
    speed = (Q(9, 130)*(active-Q(20, 3)*starts) - Q(6, 65)*ingress)/Z
    assert Q(3, 100)*f <= speed <= Q(3, 40)*f
    return nonempty, speed, Z/(2*4**m)


def surviving_paths(m, L, steps):
    """All tap pairs. Compare surviving heights and clock rewards until edit."""
    checks = 0
    words = list(product(range(2), repeat=m))
    for A, B, replay in product(range(2**m), range(2**(m+1)), (False, True)):
        live = {(w, p, 0): 1 for w, p in product(words, repeat=2)}
        law = [4**m] + [0]*L
        match = (A == B == 0) if replay else (B == 2*A)
        for t in range(steps):
            nxt, reward = {}, 0
            # Build the physical chain with integer weights out of 320.
            for (w, p, i), mass in live.items():
                for b, a, d in product(range(2), repeat=3):
                    v, q, x = advance(A, B, list(w), list(p), b, a if replay else b, d)
                    for h, motor in product(range(2), repeat=2):
                        if not motor and not h and i == 0:
                            continue
                        wt = mass*(1 if d else 3)*(2 if h else 3)*(3 if motor else 1)
                        j = min(L, max(0, i+(h-x if motor else 2*h-1)))
                        key = tuple(v), tuple(q), j
                        nxt[key] = nxt.get(key, 0)+wt
                        if motor:
                            reward += wt*(j-i)
            # Independent walk weights out of 80. Maintenance gives 8 and 12.
            up, dn = (26, 21) if match and t >= A.bit_length() else (20, 30)
            new, expected = [0]*(L+1), 0
            for i, mass in enumerate(law):
                new[i] += 4*mass*(80-up-dn)
                new[min(i+1, L)] += 4*mass*up
                new[max(i-1, 0)] += 4*mass*(dn if i else dn-12)
                expected += 4*mass*((up-8)*(i<L)-(dn-12)*(i>0))
            assert reward == expected
            assert new == [sum(v for (_, _, h), v in nxt.items() if h == j)
                           for j in range(L+1)]
            live, law = nxt, new
            checks += 1
    return checks


def full_chain(L, replay):
    """m=1. Build the physical transition kernel without any matching test."""
    states = list(product(range(2), range(4), range(2), range(2), range(L+1)))
    ix = {s: i for i, s in enumerate(states)}
    n = len(states)
    mat = [[Q(0)]*(n+1) for _ in states]
    reward, reset = [Q(0)]*n, [Q(0)]*n
    for c, (A, B, w, p, hgt) in enumerate(states):
        mat[c][c] -= 1
        for b, other, d, h, motor in product(range(2), repeat=5):
            pi = Q(1, 4)*Q(1 if d else 3, 4)*Q(2 if h else 3, 5)*Q(3 if motor else 1, 4)
            W, P, x = advance(A, B, [w], [p], b, other if replay else b, d)
            if not motor and not h and hgt == 0:
                reset[c] += pi
                for j, a, q in product(range(3), range(2), range(2)):
                    taps = (A + 2*B) ^ (1 << j)
                    mat[ix[taps % 2, taps//2, a, q, 0]][c] += pi/12
            else:
                y = min(L, max(0, hgt + (h-x if motor else 2*h-1)))
                if motor:
                    reward[c] += (y-hgt)*pi
                mat[ix[A, B, W[0], P[0], y]][c] += pi
        assert sum(row[c] for row in mat) == 0
    mat[-1] = [Q(1)]*(n+1)
    for i in range(n):
        j = next(j for j in range(i, n) if mat[j][i])
        mat[j], mat[i] = mat[i], mat[j]
        div = mat[i][i]
        mat[i] = [v/div for v in mat[i]]
        for j in range(n):
            if i != j and mat[j][i]:
                v = mat[j][i]
                mat[j] = [x-v*y for x, y in zip(mat[j], mat[i])]
    pi = [r[-1] for r in mat]
    assert min(pi) >= 0 and sum(pi) == 1
    _, speed, life = episode(1, L, replay)
    assert sum(a*b for a, b in zip(pi, reward)) == speed
    assert sum(a*b for a, b in zip(pi, reset)) == 1/life
    return n


if __name__ == '__main__':
    p = prep(Q(1, 2))
    assert Q(13, 88)*p + Q(75, 88)*prep(p) == Q(1, 4)
    print('Register inversions:', sum(check_register(m) for m in range(1, 4)))
    print('Period identities:', sum(oscillator(m) for m in range(1, 8)))
    print('Filter and memory checks:', sum(filters(m) for m in range(1, 5)))
    print('Surviving laws and rewards:', surviving_paths(2, 3, 12))
    print('Full chain sizes:', [full_chain(L, r) for L, r in product((1, 2), (False, True))])
    lam = 3/8 + sqrt(3/8)
    print('Threshold slope and log correction:', log(2/lam)/log(26/21), 1.5/log(26/21))
    print('m    f(L=3m)   f(L=4m)   f(L=5m)   speed(L=4m)   replay speed(L=4m)')
    for m in (4, 8, 16, 32, 64, 128, 256):
        f3, f4, f5 = [episode(m, i*m) for i in (3, 4, 5)]
        ctrl = episode(m, 4*m, True)
        assert ctrl[0] == 0
        print(m, *(f'{float(x):.9g}' for x in (f3[0], f4[0], f5[0], f4[1], ctrl[1])))
