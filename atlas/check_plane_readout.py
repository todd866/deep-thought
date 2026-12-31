"""One decaying record and a refreshed record. No third-party dependencies."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def signed(L):
    """All ordered pairs, both Fourier signs, pressure projection and plane sum."""
    H, K = 8*L, 10*L
    block = range(L, 2*L)
    waves = {}

    def add(p, v):
        assert dot(p, v) == 0 and 6*L <= max(map(abs, p)) <= K
        for sign in (1, -1):
            f = tuple(sign*u for u in p)
            assert f not in waves
            waves[f] = tuple(Q(u)/2 for u in v)

    add((H, 0, 0), (0, 1, 0))
    want = {}
    for i, j, k in product(block, repeat=3):
        x = (-1)**k * (i + 3*j + 9*k)
        add((i-H, j, k), (0, Q(-x*k, K), Q(x*j, K)))
        b, d = i*i+j*j+k*k, 2*H*(H-i)
        want[i, j, b, d] = Q(i*j*k*x, 2*K*d)
    got = {}
    for (p, A), (q, B) in product(waves.items(), repeat=2):
        r = tuple(u+v for u, v in zip(p, q))
        i, j, k = r
        if i not in block or j not in block or abs(k) > 4*L:
            continue
        b = dot(r, r)
        d = dot(p, p) + dot(q, q) - b
        assert d >= 24*L*L
        C = tuple(B[t] - r[t]*dot(B, r)/b for t in range(3))
        assert dot(C, r) == 0
        # Twice the positive complex coefficient is the real cosine amplitude.
        key = i, j, b, d
        v = -2 * dot(A, q) * (i*C[1] - j*C[0]) / d
        got[key] = got.get(key, 0) + v
    assert got == want
    return len(got)


def inv_row(nodes, i):
    """Coefficients of the ith Lagrange polynomial, lowest power first."""
    poly, den = [D(1)], D(1)
    for j, v in enumerate(nodes):
        if j == i:
            continue
        den *= nodes[i] - v
        poly = [a-v*b for a, b in zip([D(0)] + poly, poly + [D(0)])]
    return [c/den for c in poly]


def test(L, F):
    H, K, i, j = 8*L, 10*L, L, L
    d, h = 2*H*(H-i), i*i+j*j
    ks = [L + a*(L//F) for a in range(F)]
    assert 1 <= F <= L and max(ks) < 2*L

    def heat(w):
        return (-D(w)/K**2).exp()

    with localcontext() as ctx:
        ctx.prec = 90 + 4*F
        nodes = [heat(k*k) for k in ks]
        factors = [D(i*j*k)/(2*K*d) for k in ks]
        times = range(1, F+1)
        row = [heat(t*h)*(1-heat(t*d)) for t in times]
        # Direct Duhamel matrix, independently of factorisation.
        M = [[f*(heat(t*(h+k*k))-heat(t*(h+k*k+d))) for f, k in zip(factors, ks)]
             for t in times]
        msg = [D((-1)**a * (a+1)) for a in range(F)]
        y = [dot(r, msg) for r in M]
        norm = D(0)
        for a in range(F):
            w = [u/(v*nodes[a]*factors[a]) for u, v in zip(inv_row(nodes, a), row)]
            assert abs(dot(w, y)-msg[a]) < D('1e-45')
            norm = max(norm, sum(map(abs, w)))
        # At the next boundary set the linear amplitudes by increments,
        # leaving every second-order mode alone. Kill the old output at F+1.
        for a, k in enumerate(ks):
            r = heat(h+k*k)
            v = r**F * (1-heat(F*d))
            clean = -msg[a]*v/(1-heat(d))
            assert abs(clean) <= 2*abs(msg[a])
            old = M[-1][a]*msg[a]
            assert abs(r*old + M[0][a]*clean) < D('1e-45')
        # Repeat only the first normal mode. Maintain the two linear waves
        # with kicks, retain older quadratic motion, difference it out.
        decay = heat(h+ks[0]**2)
        g = M[0][0]
        old = D(0)
        for t, x in enumerate(msg):
            current = sum(g*msg[u]*decay**(t-u) for u in range(t+1))
            assert abs((current-decay*old)/g - x) < D('1e-45')
            old = current
        print(f'K={K} F={F:3}  passive inverse={norm:.4E}  refreshed bound={2/g:.4E}')


if __name__ == '__main__':
    print('Exact plane coefficients:', sum(signed(L) for L in (1, 2, 3, 4)))
    for F in (1, 4, 8, 16, 32, 64, 100):
        test(100, F)
