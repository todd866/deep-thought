"""Hidden uniform signed target, redrawn independently between blocks."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def probability(coords, word):
    """Exact probability by summing the paths of the switching recorder."""
    xs = tuple(map(F, coords))
    if not xs or any(abs(x) > 1 for x in xs) or any(b not in (0, 1) for b in word):
        raise ValueError("expected bounded coordinates and a binary word")
    scale = 2*len(xs)
    total = F(0)
    for x in xs:
        for start in (-1, 1):
            p, sign = F(1), start
            for bit in word:
                hit = (1+sign*x)/scale
                p *= hit if bit else 1-hit
                if bit:
                    sign *= -1
            total += p
    return total/scale


def powers(d, prefixes):
    """Recover sums of x^(2j) from probabilities of 2j consecutive hits."""
    if d < 1:
        raise ValueError("positive dimension required")
    sums = [F(d)]
    for k, p in enumerate(prefixes, 1):
        value = d*(2*d)**(2*k)*F(p)
        sums.append((-1)**k*(value-sum((-1)**j*comb(k,j)*sums[j] for j in range(k))))
    return tuple(sums[1:])


def polynomial(d, prefixes):
    """Descending coefficients of the monic polynomial of squared coordinates."""
    if len(prefixes) < d:
        raise ValueError("need d even prefix probabilities")
    moments = powers(d, prefixes[:d])
    coeff = [F(1)]
    for k in range(1, d+1):
        coeff.append(-sum(coeff[k-j]*moments[j-1] for j in range(1,k+1))/k)
    return tuple(coeff)


def critical_graph():
    """At a tangency, octants differing in the missing sign share a vertex."""
    edges = []
    for signs in product((-1, 1), repeat=3):
        vertices = [tuple(0 if i == j else s for i, s in enumerate(signs)) for j in range(3)]
        edges.extend(combinations(vertices, 2))
    return tuple(edges)
