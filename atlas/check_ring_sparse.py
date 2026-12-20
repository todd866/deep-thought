"""Exact dyadic signals, zero extended to the right, in half turns."""
from itertools import product
from fractions import Fraction


def update(a, sign):
    return [x + sign*y for x,y in zip(a, a[1:] + [0])]


def check(k, bits):
    # Sensors visit different sites before full coverage.
    sites = [(t*t+1, 3*t+5) for t in range(k)]
    start = max(max(row) for row in sites) + 2*k + 1
    a = [0]*start + [bit * (-1)**j for bit in bits for j in range(k+1)]
    for _ in range(k):
        a = update(a, -1)
    den = 2**k
    assert max(map(abs,a)) <= den
    assert not any(a[:start-k])
    assert a[start::k+1] == [den*bit for bit in bits]
    for t in range(k+8):
        if t < k:
            assert all(a[i] == 0 for i in sites[t])
        else:
            assert max(map(abs,a))*2**k <= den
        a = update(a, 1)
        den *= 2


def inverse(a, modulus):
    # Evolve real lifts, wrap only the observed samples.
    a = [Fraction(x) for x in a]
    row = []
    while a:
        row.append(a[0] % modulus)
        a = [(x+y)/2 for x,y in zip(a,a[1:])]
    decoded = []
    while row:
        decoded.append(row[0])
        row = [(2*y-x) % modulus for x,y in zip(row,row[1:])]
    return decoded


if __name__ == "__main__":
    for k in range(1, 10):
        for bits in product((0,1), repeat=5):
            check(k, bits)
    for vals in product(range(5), repeat=5):
        assert inverse([v + 5*(j-2) for j,v in enumerate(vals)], 5) == list(vals)
    print("288 noisy records and 3125 exact reconstructions passed")
