"""Exact three-tick emission laws and hidden drift controls."""
from fractions import Fraction as F

if __package__:
    from .square_direction import law
else:
    from square_direction import law


def emissions(xs):
    """Two equally weighted labels, two slots, return displacement ±1/10."""
    if len(xs) != 2 or any(not 0 <= x < F(3, 5) for x in xs):
        raise ValueError("need two nonnegative magnitudes with short length > 1/10")
    out = {}
    for s in (-1, 1):
        dist = {}
        for x in map(F, xs):
            for w, p in law((1+x)/4, (1-x)/4, 2, F(s, 20), range(3)).items():
                dist[w] = dist.get(w, 0)+p/2
        out[s] = dist
    return out


def event_stats(dist):
    p, q = (dist[s][1, 0, 1] for s in (1, -1))
    return (p+q)/2, (p-q)/2


def markov_recover(c1, c2):
    """Lag-one and lag-two covariances of the 101 indicator."""
    if not c1 or c2 <= 0:
        raise ValueError("need nonzero persistence and positive amplitude")
    rho, square = F(c2, c1), F(c1*c1, c2)
    if abs(rho) > 1:
        raise ValueError("invalid persistence")
    return rho, square


def paired_moments(single, both, triple_hit):
    """Return the two squared magnitudes as a monic polynomial's roots."""
    mu = F(3, 80)
    mean_squared = 80**2*(F(both)-2*mu*F(single)+mu**2)
    second = 1-16*(F(triple_hit)+F(1, 40))
    if not 0 <= mean_squared <= second or second > 2*mean_squared:
        raise ValueError("inconsistent first and second moments")
    return (F(1), -2*second, (2*mean_squared-second)**2)


def paired_event(dist, plus):
    """Conditionally independent banks with common sign of arbitrary bias."""
    plus = F(plus)
    if not 0 <= plus <= 1:
        raise ValueError("invalid sign probability")
    p, q = (dist[s][1, 0, 1] for s in (1, -1))
    return plus*p+(1-plus)*q, plus*p*p+(1-plus)*q*q
