"""Test the periodic witnesses and the causal two-world construction."""
from itertools import product


def universal(k, P):
    word = ""
    periods = {}
    for j, bits in enumerate(product("01", repeat=k)):
        w = "".join(bits)
        periods[w] = P-len(word)
        middle = P-2*len(word) if j+1 == 2**k else k
        word = word+w.ljust(middle, "0")+word
    assert len(word) == P
    for w, p in periods.items():
        assert 0 < p <= P
        assert (word[:p]*2)[:P+k] == word+w
    return word, periods


def simulate(p, k, action):
    x, periods = universal(k, p)
    t = "".join(str(int(b) ^ action(x[:i])) for i, b in enumerate(x))
    y = ""
    for i in range(p+k):
        y += str(int(t[i%p]) ^ action(y))
    assert y[:p] == x
    q = periods[y[p:]]
    assert y == (x[:q]*2)[:p+k]


if __name__ == "__main__":
    # P=3, k=1. Fifteen binary decision nodes through the fourth tick.
    for tree in range(1 << 15):
        simulate(3, 1, lambda s: (tree >> (int("1"+s, 2)-1)) & 1)
    for p, k in [(30, 2), (765, 3), (1000, 3)]:
        for seed in range(16):
            simulate(p, k, lambda s: ((s.count("1")+seed) >> (len(s)%5)) & 1)
    universal(4, 4*(2**16-1))
    print("32768 exhaustive policies, 48 longer feedback tests, all 16 four-bit suffixes passed")
