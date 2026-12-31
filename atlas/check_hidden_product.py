"""Hidden Fourier products. Exact signed convolution and a positive-time check."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def modes(L, labels, left, right):
    H = 8*L
    waves = {}
    for (x, y, z), f, g in zip(labels, left, right):
        for k, v, c in [((x+H, y, z), (-y, H+x, 0), f),
                        ((x-H, y, z), (-z, 0, x-H), g)]:
            assert dot(k, v) == 0 and 6*L <= max(map(abs, k)) <= 10*L
            for sign in (1, -1):
                p = tuple(sign*u for u in k)
                assert p not in waves
                waves[p] = tuple(Q(c*u, 2*H) for u in v)
    return waves


def response(L, labels, left, right):
    # All ordered pairs, including self terms. Return exact coefficients
    # multiplying each divided heat difference, grouped by output wave.
    K = 10*L
    waves = modes(L, labels, left, right)
    out = {add(a, a): {} for a in labels}
    for (p, A), (q, B) in product(waves.items(), repeat=2):
        k = add(p, q)
        if k not in out:
            continue
        b, d = dot(k, k), dot(p, p)+dot(q, q)
        assert 0 < b < d
        projected = tuple(B[j] - k[j]*dot(B, k)/b for j in range(3))
        assert dot(projected, k) == 0
        factor = -2*dot(A, q)*(k[0]*projected[1]-k[1]*projected[0]) / K**2
        row = out[k]
        row[b, d] = row.get((b, d), 0)+factor
    return list(out.values())


def diagonal(L, label):
    x, y, z = label
    H, K = 8*L, 10*L
    b = 4*dot(label, label)
    d = b//2 + 2*H**2
    weight = Q(2*x*z*(H+x), H*K**2)
    assert Q(1, 50) <= weight <= Q(1, 10)
    return (b, d), weight


def compare(L, labels, left, right):
    raw = response(L, labels, left, right)
    for i, row in enumerate(raw):
        key, factor = diagonal(L, labels[i])
        assert set(row) == {key}
        assert row[key] == factor*left[i]*right[i]
    return raw


def strassen(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return [a+d, c+d, a, d, a+b, c-a, b-d], [e+h, e, f-h, g-e, h, e+f, g+h]


def combine(v):
    a, b, c, d, e, f, g = v
    return [a+d-e+g, c+e, b+d, a-b+c+f]


def answer(x, y):
    return [sum(x[2*i+k]*y[2*k+j] for k in range(2)) for i, j in product(range(2), repeat=2)]


def physical_read(L, labels, x, y):
    # Evaluate the divided difference from the two decays. Calibrate
    # independently by averaging the intervening powers.
    def dec(q):
        return Decimal(q.numerator)/q.denominator
    with localcontext() as ctx:
        ctx.prec = 58
        Z = (-Decimal(1)/(10*L)**2).exp()
        out = []
        for label, row in zip(labels, response(L, labels, *strassen(x, y))):
            val = sum(dec(w)*(Z**b - Z**d)/((d-b)*(1-Z)) for (b, d), w in row.items())
            (b, d), gain = diagonal(L, label)
            avg = sum(Z**j for j in range(b, d))/(d-b)
            out.append(val/(dec(gain)*avg))
        error = max(abs(g-h) for g, h in zip(combine(out), answer(x, y)))
        assert error < Decimal("1e-48")
        print("Scaled time 1, maximum absolute error", error)


def main():
    labels = list(product((2, 3), repeat=3))[:7]
    basis = [[int(i == j) for i in range(4)] for j in range(4)]
    for x, y in product(basis, repeat=2):
        raw = compare(2, labels, *strassen(x, y))
        decoded = [sum(r.values())/diagonal(2, a)[1] for r, a in zip(raw, labels)]
        assert combine(decoded) == answer(x, y)
    print("All 16 matrix basis pairs exact with seven slots")
    physical_read(2, labels, [2, -3, 5, 7], [1, 4, -2, 9])
    # A larger progression-free family and a deliberately bad midpoint.
    labels = list(product((8, 9, 11, 12), repeat=3))
    compare(8, labels, list(range(64)), [3-i for i in range(64)])
    print("Signed and self interactions checked on 64 simultaneous slots")
    bad = [(3, 3, 3), (4, 3, 3), (5, 3, 3)]
    middle = response(3, bad, [1, 0, 0], [0, 0, 1])[1]
    assert sum(middle.values()) != 0
    print("Negative control detects a spurious middle product", sum(middle.values()))
    for b, d in ((1, 5), (17, 93), (48, 72)):
        for z in (Q(0), Q(1, 2), Q(9, 10), Q(1)):
            avg = sum(z**j for j in range(b, d))/(d-b)
            assert avg*(1-z)*(d-b) == z**b-z**d
            assert (z == 1) == (avg == 1)
            assert (z == 0) == (avg == 0)


if __name__ == "__main__":
    main()
