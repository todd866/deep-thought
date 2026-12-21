"""Construct the two feedback words from observations alone."""
from itertools import product


def forecasts(u, k):
    n = len(u)
    return { (u[:p] * ((n+k)//p+1))[n:n+k] for p in range(1, n+1)
             if u[p:] == u[:n-p] }


def choose(xs, ys):
    bad = {int(x, 2)^int(y, 2) for x in xs for y in ys}
    k = len(next(iter(xs)))
    a = next(i for i in range(1 << k) if i not in bad)
    return format(a, f"0{k}b")


def xor(x, y):
    return "".join(str(int(a != b)) for a,b in zip(x,y,strict=True))


def trial(h, P, r, k, truth):
    u = h[:P-r]
    early = forecasts(u, r)
    a = choose(early, early)
    v = h[P-r:P]
    if truth:
        v = xor(v, a)
    x, y = u+v, u+xor(v, a)
    xs, ys = forecasts(x, k), forecasts(y, k)
    assert min(len(xs), len(ys)) <= r
    b = choose(xs, ys)
    z = h[P:P+k]
    if truth:
        z = xor(z, b)
    assert (z in xs, xor(z, b) in ys) == (not truth, bool(truth))


if __name__ == "__main__":
    count = 0
    for p in range(1, 11):
        for bits in product("01", repeat=p):
            x = "".join(bits)
            for truth in (0, 1):
                trial((x*14)[:14], 10, 3, 4, truth)
                count += 1
    for p in (1, 2, 5, 29, 497, 991, 992, 999, 1000):
        for truth in (0, 1):
            trial((("0"*(p-1)+"1")*1008)[:1008], 1000, 9, 8, truth)
            count += 1
    print(count, "feedback trials passed")
