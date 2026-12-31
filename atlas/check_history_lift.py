"""Exact checks for a four-write delay and a finite weight."""
from fractions import Fraction as Q
from itertools import product
from math import comb

bits = (0, 1)
words = list(product(bits, repeat=4))


def shift(p, d, b):
    return tuple(t ^ b for t in (d, *p[:3])), p[3]


def gate(cap, n, x, h):
    # Use the two allowed transitions directly, independent of Lean's formula.
    if (x, h) == (0, 1) and n < cap:
        return n + 1, 1, 0
    if (x, h) == (1, 0) and n:
        return n - 1, 0, 1
    return n, x, h


def circuit():
    for cap in range(11):
        for n, x, h in product(range(cap+1), bits, bits):
            m, y, g = gate(cap, n, x, h)
            assert (m + g, gate(cap, m, y, g)) == (n + h, (n, x, h))
            if n < cap:
                assert n + h - x <= m <= n + 1
            for p, b, c, enabled in product(words, bits, bits, bits):
                q, z = shift(p, x, b)
                u = z ^ (1-c)
                out = gate(cap, n, u, h) if enabled else (n, u, h)
                v, a, t = gate(cap, *out) if enabled else out
                old = tuple(j ^ b for j in q[1:]) + (a ^ (1-c),)
                assert (old, q[0] ^ b, v, t) == (p, x, n, h)
    print("Round trips and boundaries for capacities 0 through 10")


def streams():
    for length in range(7):
        for ds in product(bits, repeat=length):
            images = set()
            for start, bs in product(words, product(bits, repeat=length)):
                p = start
                tape = []
                for i, (d, b) in enumerate(zip(ds, bs)):
                    p, z = shift(p, d, b)
                    tape.append(z)
                    if i >= 4:
                        assert z ^ (sum(bs[i-4:i]) % 2) == ds[i-4]
                images.add((p, tuple(tape)))
            assert len(images) == 16 * 2**length
    print("Joint pipeline and tape bijections for every source word of length 0 to 6")


def bath():
    hot, cold = Q(2, 5), Q(1, 15)
    def collide(d):
        return d - d*hot*(1-cold) + (1-d)*(1-hot)*cold
    once = collide(Q(1, 2))
    skip = Q(13, 88)
    bias = skip * once + (1-skip) * collide(once)
    assert bias == Q(1, 4)
    H, B = 10**11, 280000000
    delta = Q(3, 8)**40 + H * (Q(1, 2**90) + Q(32000000, 2**128))
    mu = Q(2*comb(8, 2), comb(16, 2)) * skip * (hot - bias)
    gap = (H-B)*mu - 10**9 - 8
    exponent = gap**2 / (2*(H-B))
    assert mu == Q(91, 8800) and gap > 31000000 and exponent > 4000
    assert delta + Q(3, 8)**40 < Q(1, 10**15)
    assert (2**58 * Q(2, 3)**100)**5 < Q(1, 5) and 3*Q(4, 5)**5 < 1
    print(f"Mean {mu}, Hoeffding exponent exceeds {int(exponent)}")


def shells():
    # Exact optimal success for the blind finite port. The common
    # multiplicity of the fair tape cancels in each energy shell.
    for size in range(1, 17):
        for cap in range(size+1):
            for k in range(cap+2):
                optimum = Q(0)
                for e in range(size+1):
                    targets = sum(comb(size, e-j) for j in range(k, min(e, cap)+1))
                    optimum += min(comb(size, e), targets) * Q(2**e * 3**(size-e), 5**size)
                assert optimum <= min(1, 3*Q(2, 3)**k)
                if k == 0:
                    assert optimum == 1
                if k > cap:
                    assert optimum == 0
    print("Blind shell optima bounded through 16 hot bits")


if __name__ == "__main__":
    circuit()
    streams()
    bath()
    shells()
