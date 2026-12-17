"""Anytime evidence for q + 4t < 1/4 from complete paired trials."""
from fractions import Fraction as F
from math import comb, isqrt

# Order 00, 10, 01, 11 where first flag is forward odd, second reverse triple.
FACTORS = tuple(F(i,400) for i in (401,397,385,381))


def log_bounds(r):
    """Rational enclosure via 2 atanh((r-1)/(r+1)), for positive rationals."""
    z = (r-1)/(r+1)
    a = abs(z)
    m = 8
    while a**(2*m+1)*10**18 > 1-a*a:
        m *= 2
    value = 2*sum(z**(2*i+1)/(2*i+1) for i in range(m))
    radius = 2*a**(2*m+1)/((2*m+1)*(1-a*a))
    return value-radius,value+radius


LOW = tuple(log_bounds(r)[0] for r in FACTORS)
LIMIT = log_bounds(F(20))[1]


def certified(counts):
    """Conservatively test whether current evidence reaches 20."""
    if len(counts)!=4 or any(type(v) is not int or v<0 for v in counts):
        raise ValueError("need nonnegative integer counts in 00,10,01,11 order")
    return sum(c*x for c,x in zip(counts,LOW)) >= LIMIT


def power_certificate(*, robust=False):
    """Independent nominal events at 1.9M pairs or conditional marginal caps at 2.1M."""
    q,t = F(244,1000),F(1,1000)
    # At fixed marginals the expected inverse root is affine in the joint mass.
    joints = (F(0),t) if robust else (q*t,)
    scale = 10**12
    roots = [F(1+isqrt(scale**2*f.denominator//f.numerator),scale) for f in FACTORS]
    upper = max(sum(p*v for p,v in zip((1-q-t+j,q-j,t-j,j),roots)) for j in joints)
    # (1/upper)^N >= sum of the first 13 positive binomial terms.
    if upper>=1:
        return False
    n = 2100000 if robust else 1900000
    lower = sum(comb(n,k)*(1/upper-1)**k for k in range(13))
    # log(21/20) ≥ 1/21 absorbs the rational enclosure widths.
    slack = log_bounds(F(20))[1]-log_bounds(F(20))[0]
    slack += n*max(log_bounds(f)[1]-log_bounds(f)[0] for f in FACTORS)
    return slack < F(1,21) and lower**2 > 21*400


def cycle_decision(scores, bound):
    """True for signal, False for null, None for a rate outside both.

    Assumes a noiseless periodic stream of period at most bound. A compatible
    prefix cannot establish that assumption for the unseen future.
    """
    if type(bound) is not int or bound < 1 or len(scores) != 2*bound-1:
        raise ValueError("need exactly 2*bound-1 scores for a positive bound")
    if any(type(x) is not int or x not in (0, 1, 4, 5) for x in scores):
        raise ValueError("expected Q + 4T scores")
    # Prefix function. The complement of the longest proper border is
    # the shortest period, even when the last repetition is incomplete.
    border = [0] * len(scores)
    for i in range(1, len(scores)):
        j = border[i-1]
        while j and scores[i] != scores[j]:
            j = border[j-1]
        border[i] = j + (scores[i] == scores[j])
    p = len(scores) - border[-1]
    if p > bound:
        raise ValueError("prefix violates period bound")
    word = scores[:p]
    if 4*sum(word) >= p:
        return False
    if (1000*sum(x % 2 for x in word) <= 244*p and
            1000*sum(x // 4 for x in word) <= p):
        return True
    return None


def noisy_cycle_decision(scores, bound, errors):
    """Separate the two promised periodic classes with <= errors substitutions.

    Read 2*bound-1+5000*errors ticks. Outside the promise either output is
    possible. True denotes the alternative. Time O(bound^2 + errors).
    """
    if (type(bound) is not int or bound < 1 or type(errors) is not int or
            errors < 0 or len(scores) != 2*bound-1+5000*errors):
        raise ValueError("invalid bound, error budget or record length")
    prefix = [0]
    for x in scores:
        if type(x) is not int or x not in (0, 1, 4, 5):
            raise ValueError("expected Q + 4T scores")
        prefix.append(prefix[-1] + 1000*x - 249)
    for width in range(5000*errors+1, 5000*errors+bound+1):
        if all(prefix[i+width] < prefix[i] for i in range(bound)):
            return True
    return False
