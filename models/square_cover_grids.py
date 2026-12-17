"""Probability of no detected change with fixed random rounding grids."""
from math import cos, sin, pi, sqrt, prod
from models.square_cover import record


def invisible(frames, width):
    """Independent uniform grid phases and one shared uniform phase."""
    if not width > 0 or not frames or any(f.keys()!=frames[0].keys() for f in frames):
        raise ValueError("need positive spacing and aligned records")
    factors, intervals = [], []
    for key in frames[0]:
        values = [frame[key] for frame in frames]
        lo, hi = min(values), max(values)
        span = (hi-lo)/width
        if span >= 1:
            return 0., 0.
        factors.append(1-span)
        left = (lo/width)%1
        right = left+span
        intervals.append((left,min(1.,right)))
        if right>1:
            intervals.append((0.,right-1))
    end = covered = 0.
    for l,r in sorted(intervals):
        covered += max(0.,r-max(l,end))
        end = max(end,r)
    return prod(factors), max(0.,1-covered)


def experiment(d,a=1/20):
    m = d//2
    def direction(t):
        return (cos(pi*t)/sqrt(m),)*m+(sin(pi*t)/sqrt(m),)*m+(0.,)*(d%2)
    return invisible([record(direction(i/8),a) for i in range(9)],2*a/d)


if __name__ == '__main__':
    for d in (8,16,32,64):
        print(d,*experiment(d))
