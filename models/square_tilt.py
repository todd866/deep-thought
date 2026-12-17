"""Certificates for bins of four tilted real readouts."""
from itertools import permutations, product, combinations
from math import prod
from fractions import Fraction as F

CUBE = tuple(product((-1,1), repeat=4))
PARITY = tuple(map(prod, CUBE))


def mask(indices):
    return sum(1 << i for i in indices)


def orbit(indices):
    out = set()
    for p in permutations(range(4)):
        perm = [sum(((j >> k) & 1) << p[k] for k in range(4)) for j in indices]
        for t in range(16):
            out.add(mask(j ^ t for j in perm))
    return out


def members(m):
    return tuple(i for i in range(16) if m >> i & 1)


def classes():
    unseen = set(range(1 << 16))
    while unseen:
        m = min(unseen)
        group = orbit(members(m))
        unseen.difference_update(group)
        yield members(m), len(group)


def balanced(indices):
    return all(sum(CUBE[i][j] for i in indices) == 0 for j in range(4))


def size(indices):
    return abs(sum(PARITY[i] for i in indices))


def simple(indices):
    if not size(indices):
        return ()
    for n in range(size(indices)+(size(indices)%2),len(indices)+1,2):
        for s in combinations(indices,n):
            if balanced(s):
                return s
    return None


EXTRA = {
    (0,7,9,10,12): (0,7,7,9,10,12),
    (0,3,7,9,10,12): (0,7,7,9,10,12),
    (0,3,5,7,9,10,12): (0,3,7,7,9,10,12,12),
}


def sufficient(indices, sample):
    if not sample:
        return size(indices) == 0
    n = len(sample)
    return (set(sample) <= set(indices) and balanced(sample) and
            n**n >= size(indices)**n * prod(sample.count(i) for i in sample))


def negative_witnesses(pending):
    for r in range(1, 5):
        for exponents in product(range(-r,r+1), repeat=4):
            if max(map(abs,exponents)) != r:
                continue
            powers = [sum(a*b for a,b in zip(exponents,v)) for v in CUBE]
            for base in (F(2), F(5,4), F(4)):
                den = (base.numerator*base.denominator)**(4*r)
                weights = [int(den*base**p) for p in powers]
                for indices in tuple(pending):
                    if sum(weights[i] for i in indices) < size(indices)*den:
                        pending.remove(indices)
                        yield indices, tuple(base**a for a in exponents)
                if not pending:
                    return
    if pending:
        raise ArithmeticError(pending)


def classify():
    yes, pending = {}, set()
    for indices, _ in classes():
        sample = EXTRA.get(indices) or simple(indices)
        if sample is None:
            pending.add(indices)
        elif sufficient(indices, sample):
            yes[indices] = sample
        else:
            raise ArithmeticError(indices)
    return yes, dict(negative_witnesses(pending))


def counts(yes):
    """Count ordered four-answer maps by first joining two bins at a time."""
    good = set()
    for indices in yes:
        good.update(orbit(indices))
    pairs = {}
    for indices, _ in classes():
        m = mask(indices)
        s = m
        count = 0
        while True:
            count += s in good and (m ^ s) in good
            if not s:
                break
            s = (s-1) & m
        pairs.update(dict.fromkeys(orbit(indices), count))
    return len(good), sum(pairs[m]*pairs[m ^ 65535] for m in pairs)


if __name__ == '__main__':
    yes, no = classify()
    print(len(yes), len(no), counts(yes))
