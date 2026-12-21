"""Exhaustive check of the short-circuit observer, including a negative control."""
from itertools import product
from fractions import Fraction


def observe(p, word):
    reads = []

    def read(i):
        reads.append(i)
        return word[i % len(word)]

    first = read(0)
    for j in range(1, p):
        changed = read(j)
        if changed != first:
            return read(p+j) == changed, reads
    return read(p) == first, reads


def has_half(word):
    n = len(word)
    return any(all(word[(i+2*m) % n] == word[(i+1) % n]
                   for i in range(n)) for m in range(n))


if __name__ == '__main__':
    for p in (3, 7, 15):
        total = count = worst = width = 0
        for length in (p, p+1):
            for word in product((0, 1), repeat=length):
                verdict, sites = observe(p, word)
                assert verdict == has_half(word)
                worst = max(worst, len(sites))
                width = max(width, max(sites)+1)
                total += len(sites)
                count += 1
        assert (worst, width) == (p+1, 2*p)
        assert Fraction(total, count) == 4 - Fraction(1, 2**(p-2))
        print(p, count, worst, width, total/count)
    control = (0, 0, 1)*2
    assert has_half(control) and not observe(5, control)[0]
