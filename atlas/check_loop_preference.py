"""Explicit joint sums over binary phases and edge labels, no transfer recursion."""
from itertools import product
from collections import Counter
from math import prod


def check(n, q):
    words = list(product(range(2), repeat=n))
    weights = Counter()
    for h in words:
        gradients = tuple(h[i] ^ h[(i+1) % n] for i in range(n))
        for x in words:
            weights[x] += prod(1+q*(u == v) for u, v in zip(x, gradients))
    for x, w in weights.items():
        assert w == (q+2)**n + (-1)**sum(x) * q**n
    for i in range(n):
        partial = Counter()
        for x, w in weights.items():
            partial[x[:i]+x[i+1:]] += w
        assert set(partial.values()) == {2*(q+2)**n}
    # A fresh independent draw supplies a shuffled parity record for the first n-1 bits.
    total = sum(weights.values())
    predict = Counter()
    actual = Counter()
    for x, w in weights.items():
        predict[sum(x[:-1])%2] += w
        actual[x[-1]] += w
    assert 2*sum(predict[b]*actual[b] for b in range(2)) == total**2
    return len(words)**2


if __name__ == "__main__":
    print(sum(check(n,q) for n in range(3,8) for q in (0,1,8)), "joint configurations passed")
    for n in (3, 10, 30):
        print(n, f"{50*(1+0.8**n):.4f}%")
