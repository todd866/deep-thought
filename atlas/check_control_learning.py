"""Cross-check the two-block decoder against direct stream simulation."""
from math import isqrt


def estimate(n, i, block):
    start = n**4
    split = (n*n+1)**2
    assert len(block) == 4*n*n + 4

    def probe(q):
        def get(t):
            j = i % q + q*(t//q+1)
            assert t <= j < (isqrt(t)+1)**2
            return block[j-start]
        return get(start) ^ get(split)
    return any(all(probe(r*s) for s in range(1, n+1)) for r in range(1, n+1))


def run(n, m, h, noise_end=0):
    return [h(j) ^ (m(j) & (isqrt(j) % 2)) ^ (j < noise_end)
            for j in range(n**4, (n*n+2)**2)]


def periodic(p, word):
    return lambda j: (word >> (j % p)) & 1


def valuation(i):
    return ((i+1) & -(i+1)).bit_length()-1


if __name__ == "__main__":
    checks = 0
    for p in range(1, 6):
        for word in range(1 << (2*p)):
            m, h = periodic(p, word), periodic(p, word >> p)
            for n in (p, p+1):
                data = run(n, m, h)
                for i in range(p):
                    assert estimate(n, i, data) == m(i)
                    checks += 1
    m = lambda i: valuation(i) % 2
    h = lambda i: int(valuation(i) % 3 == 0)
    for n in range(4, 34):
        data = run(n, m, h, noise_end=250)
        for i in range(64):
            if 2**(valuation(i)+1) <= n:
                assert estimate(n, i, data) == m(i)
                checks += 1
    print(checks, "periodic and locally recurring estimates verified")
