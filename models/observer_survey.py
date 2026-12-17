"""Multiscale detector. Times are fractions of the observation duration."""
from math import ceil, log, pi, sqrt, dist


def schedule(length, sigma, height=False):
    if length < pi or sigma < 0:
        raise ValueError("need VT >= π and nonnegative noise standard deviation")
    size = 1
    j = 0
    while size < 2*length:
        tau = size / length
        repeats = max(1, ceil(32*sigma**2*(j+1)*log(128)/tau**(4 if height else 2)))
        yield size, repeats, tau
        size *= 2
        j += 1


def detect(length, sigma, path, rng, height=False):
    """Simulate batch averages directly. path(t) returns a public unit vector."""
    plan = [(rng.random(), m, t) for count, m, t in schedule(length, sigma, height)
            for _ in range(count)]
    for time, m, tau in sorted(plan):
        p = path(time)
        sd = sigma/sqrt(m)
        if height:
            if 1 - p[2] + rng.gauss(0, sd) > tau*tau/4:
                return True
        elif dist([x+rng.gauss(0, sd) for x in p], (0, 0, 1)) > tau/2:
            return True
    return False
