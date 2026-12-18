"""One shared cyclic schedule for d unknown future questions."""
from math import ceil, log, pi, sqrt
from atlas.stream_reader import retention


def schedule(m, targets, *, align=False):
    """Targets are fractions of the joint cosine contrast 2/pi."""
    if m < 2 or not targets or not all(0 < a < 1 for a in targets):
        raise ValueError("need >=2 rounds and interior target fractions")
    x = (pi*pi/6)*m
    w = max(2, ceil(sqrt(x*log(x))))
    while retention(w)**m < max(targets):
        w *= 2
    factor = retention(w)**m
    counts = [ceil(w*t/factor) for t in targets]
    masks = [[True]*len(counts) for _ in range(w)]
    start = 0
    for j, k in enumerate(counts):
        for h in range(w-k):
            masks[(start+h)%w][j] = False
        if not align:
            start += w-k
    return tuple(tuple(row) for row in masks)


def run(masks, digits):
    """Process a stream of rounds. None means that channel stays idle."""
    w = len(masks)
    active = masks[digits[0][0]]
    sums = [0 if flag else None for flag in active]
    for row in digits:
        if len(row) != len(active):
            raise ValueError("wrong channel count")
        for i, digit in enumerate(row):
            if active[i]:
                sums[i] = (sums[i]+digit)%w
    return tuple(sums)


def fractions(m, masks):
    w = len(masks)
    marginal = [sum(col)/w for col in zip(*masks)]
    return [a*retention(w)**m for a in marginal], sum(map(all,masks))/w
