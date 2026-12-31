"""Periodic shear at time zero. Fourier coefficients are pairs of integers."""
from itertools import product
from math import lcm


def add(f, k, a, b):
    x, y = f.get(k, (0, 0))
    f[k] = x+a, y+b


def norm(f):
    return {k: a*a+b*b for k, (a, b) in f.items()}


def diff(f, axis):
    return {k: (-b*k[axis], a*k[axis]) for k, (a, b) in f.items()}


def averaged_product(f, g):
    # Compute a convolution, discarding nonzero x wave numbers.
    out = {}
    for (k, j), (a, b) in f.items():
        for (l, h), (c, d) in g.items():
            if k+l == 0:
                add(out, (0, j+h), a*c-b*d, a*d+b*c)
    return {k: v for k, v in out.items() if v != (0, 0)}


def trial(phases):
    m = len(phases)
    # S multiplies each input coefficient. Each (c,s) is 5*(cos,sin).
    S = 10*lcm(*range(1, m+1))
    v, w, target = {}, {}, {}
    for j, (c, s) in enumerate(phases, 1):
        assert c*c + s*s == 25
        n = (2*m+1)*j
        for t in [-1, 1]:
            add(v, (t*n, 0), S//2, 0)
            add(w, (0, t*j), S//(2*j), 0)
            add(w, (t*n, t*j), s*S//10, -t*c*S//10)
            # Fourier coefficient of the predicted derivative times 4*S^2.
            target[0, t*j] = (-j*S*S//2 - j*c*S*S//5, -t*j*s*S*S//5)
    wx, wy, vx = diff(w, 0), diff(w, 1), diff(v, 0)
    visible = {k: value for k, value in w.items() if k[0] == 0}
    record = (visible, norm(v), norm(w),
              *(averaged_product(f, f) for f in (v, w, vx, wx, wy)))
    stress = averaged_product(v, w)
    transport = averaged_product(v, wy)
    assert transport == diff(stress, 1)
    observed = {k: (-4*a, -4*b) for k, (a, b) in transport.items()}
    for k, (a, b) in visible.items():
        add(observed, k, -S*k[1]**2*a, -S*k[1]**2*b)
    assert observed == target
    # Modal energy equals |w_j|^2, with conjugate modes grouped.
    rates = []
    for j, (c, _) in enumerate(phases, 1):
        a = observed[0, j][0]
        assert 40*a == (-5-2*c)*4*S*S*j
        rates.append(-5-2*c)  # units of 1/40
    return record, tuple(rates)


def main():
    for m in range(1, 9):
        base, _ = trial([(5, 0)]*m)
        results = set()
        for phases in product([(-5, 0), (5, 0)], repeat=m):
            record, rates = trial(phases)
            assert record == base
            assert set(rates) <= {-15, 5}
            results.add(rates)
        assert len(results) == 2**m
        for phases in [[(3, 4)]*m, [(0, -5)]*m, [(-3, (-1)**j*4) for j in range(m)]]:
            assert trial(phases)[0] == base
        print(f"{m} modes, {len(results)} distinct sign patterns, identical recorded fields")


if __name__ == "__main__":
    main()
