"""How long and how often must the four-card clock be read?"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd


def overlap(k, extra, offset=0, alphabet=4):
    """Common probability mass of forward and reverse laws at length k+extra."""
    if k < 1 or extra < 0 or alphabet < 2:
        raise ValueError("require a positive width, nonnegative extra length and at least two symbols")
    reduced = alphabet//gcd(alphabet, 2)
    if extra < k:
        return F(1, reduced**extra)
    roots = gcd(k-1, reduced)
    return F(roots if offset % roots == 0 else 0, reduced**k)


def success(k, extra, offset=0, alphabet=4):
    return 1-overlap(k, extra, offset, alphabet)/2


def histories(k, length, offset=0, alphabet=4):
    """Direct forward simulation from uniform initial words, with multiplicities."""
    for word in product(range(alphabet), repeat=k):
        xs = list(word)
        for _ in range(k, length):
            xs.append((offset+sum(xs[-k:])) % alphabet)
        yield tuple(xs[:length])


def compare(records, times):
    """Bayes success on selected ticks after the full block may have been reversed."""
    times = tuple(times)
    forward, backward = Counter(), Counter()
    for xs in records:
        forward[tuple(xs[i] for i in times)] += 1
        backward[tuple(xs[-1-i] for i in times)] += 1
    return 1-F(sum((forward & backward).values()), 2*sum(forward.values()))


if __name__ == "__main__":
    for k in (2, 3, 4, 5):
        for d in (0, 1):
            print(f"width={k} offset={d} lengths={k}..{2*k}:",
                  *(str(success(k, m, d)) for m in range(k+1)))
