"""Unequal mode rates. A row is (event rate q, target weight w, pair product z)."""
from fractions import Fraction as F
from math import comb


def probability(rows, word):
    """Integrate both starting signs exactly using a^2 = q*a-z.
    A subpopulation contributes its unnormalised probability to the full law.
    """
    if any(bit not in (0, 1) for bit in word):
        raise ValueError("expected binary word")
    total = F(0)
    for q, w, z in rows:
        q, w, z = map(F, (q, w, z))
        if not (0 < q <= 1 and 0 < w <= 1 and 0 <= 4*z <= q*q):
            raise ValueError("invalid mode")
        u, v, flipped = F(1), F(0), False
        for bit in word:
            c, d = (q, -1) if flipped else (0, 1)
            if not bit:
                c, d = 1-c, -d
            u, v = u*c-v*d*z, u*d+v*c+v*d*q
            flipped ^= bool(bit)
        total += w*(u+v*q/2)
    return total


def moments(prefix, n):
    """Recover E[q^j z^k] from runs of hits followed by misses."""
    result = {}
    powers = [{0: 2}, {0: 1}]
    for j in range(2, n+1):
        terms = powers[-1].copy()
        for h, c in powers[-2].items():
            terms[h+1] = terms.get(h+1, 0)-c
        powers.append(terms)
    for k in reversed(range(n//2+1)):
        misses = [F(prefix((1,)*(2*k)+(0,)*r)) for r in range(n-2*k+1)]
        for j in range(n-2*k+1):
            value = 2*sum((-1)**r*comb(j, r)*misses[r] for r in range(j+1))
            result[j, k] = (value-sum(c*result[j-2*h, k+h]
                                    for h, c in powers[j].items() if h))/powers[j][0]
    return result


def recover(rates, weights, prefix):
    """Interpolate z for each distinct known rate from d+1 trials."""
    d = len(rates)
    if not d or len(set(rates)) != d or len(weights) != d or min(weights) <= 0:
        raise ValueError("need distinct rates and positive matching weights")
    m = moments(prefix, d+1)
    out = []
    for i, q in enumerate(rates):
        coeff = [F(1)]
        for j, r in enumerate(rates):
            if i != j:
                coeff = [(a-r*b)/(q-r) for a,b in zip([0]+coeff, coeff+[0])]
        out.append(sum(c*m[j, 1] for j,c in enumerate(coeff))/weights[i])
    return tuple(out)


def block(d, swap=False, infinite=False):
    """One of the two indistinguishable preparations through trial d."""
    if d < 1:
        raise ValueError("positive block size required")
    base = F(2, 5*2**d) if infinite else F(2, 3*d-1)
    mass = F(1, 2**d) if infinite else F(1)
    return tuple((base*(1+F(i, d)), mass*comb(d-1, i)/2**(d-1),
                  base**2*(1+((i+int(swap)) % 2))/16) for i in range(d))
