"""Regular-clock controls for horizontal half-turn detection."""
from math import ceil, cosh, exp, log, pi, sin, sqrt


def grid(length, sigma, height=False):
    """Return the number of blocks and observations per block."""
    if length < pi or sigma < 0:
        raise ValueError("need VT >= π and nonnegative noise scale")
    blocks = ceil(4*length**2)
    factor = length**2 if height else sqrt(blocks)
    return blocks, max(1, ceil(8*sigma**2*length**2*factor))


def detect(length, sigma, path, rng, height=False):
    """Simulate the noise of each block mean in one draw per channel."""
    blocks, repeats = grid(length, sigma, height)
    sd = sigma/sqrt(repeats)
    n = blocks*repeats
    score = 0
    for j in range(blocks):
        avg = [0., 0., 0.]
        for i in range(j*repeats, (j+1)*repeats):
            for k, value in enumerate(path(i/n)):
                avg[k] += value/repeats
        if height:
            score += 1 - avg[2] + rng.gauss(0, sd)
        else:
            avg[2] -= 1
            score += sum((v+rng.gauss(0, sd))**2 - sd**2 for v in avg)
    return score/blocks > 4/length**2


def terms(m, n, sigma):
    """Standardized squared means for m signed loops on n clock ticks."""
    if min(m, n, sigma) <= 0:
        raise ValueError("positive counts and noise required")
    b2 = (2*m-1)/m**2
    vertical = 0.
    lateral = [0.]*m
    for i in range(n):
        loop, phase = divmod(i*m, n)
        w2 = b2*sin(pi*phase/n)**2
        vertical += 4*w2*w2 / sigma**2
        lateral[loop] += 4*w2*(1-w2) / sigma**2
    return vertical, lateral


def log_second(m, n, sigma):
    h, a = terms(m, n, sigma)
    return h + sum(log(cosh(v)) if v < 20 else v + log(1+exp(-2*v))-log(2) for v in a)
