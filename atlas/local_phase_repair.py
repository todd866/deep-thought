"""Finite-grid test of the relative-phase controller in LocalPhaseRepair."""
from itertools import product
from math import isqrt, prod


def test_group(p):
    # One turn is 40p units. Each centre is exactly on this grid.
    turn = 40*p
    powers = []
    a = 1
    while 3*a <= p:
        powers.append(a)
        a *= 3
    words = [tuple(40*((r*a) % p) for a in powers) for r in range(p)]

    def decode(read):
        for r, word in enumerate(words):
            if all(min((x-y) % turn, (y-x) % turn) < 2*p for x, y in zip(read, word)):
                return r
        raise ValueError("unmatched reading")

    def quantized(x):
        return ((x+p)//(2*p) * (2*p)) % turn

    cases = 0
    for r, word in enumerate(words):
        possible = [{quantized(x+e) for e in range(1-p, p)} for x in word]
        for read in product(*possible):
            recovered = decode(read)
            assert recovered == r
            next_word = tuple((x+y) % turn for x, y in zip(words[recovered], words[1]))
            assert next_word == words[(r+1) % p]
            cases += 1
    return len(powers), cases


if __name__ == "__main__":
    primes = [p for p in range(11, 48) if all(p % i for i in range(2, isqrt(p)+1))]
    results = [test_group(p) for p in primes]
    print("groups, modes, local tests, collective period")
    print(len(primes), sum(d for d, _ in results), sum(n for _, n in results), prod(primes))
