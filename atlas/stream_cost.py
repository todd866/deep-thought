"""Entropy bounds for blank-start cosine detection with a final reset."""
from math import ceil, exp, log, log2, pi, sqrt
from atlas.parity_ledger import binary
from atlas.stream_reader import optimum, states

A = 2/pi
S = pi*pi/6


def radius(n):
    """Supporting line scale in nats."""
    if n < 3:
        raise ValueError("require at least three angles")
    l = log(S*(n-1))
    return (l+1+log(l))/2


def lower(n, target):
    if not 0 < target < A:
        raise ValueError("need interior contrast")
    return max(0., radius(n)/log(2)*(target/A-exp(-S*(n-1))))


def gated(n, target, width):
    """Number of active first bins, achieved contrast and loss in bits."""
    if width < 2 or width%2 or not 0 < target < A:
        raise ValueError("need even width and interior contrast")
    c = optimum(n, width)
    if c < target:
        raise ValueError("insufficient width")
    k = min(width, ceil(target/c*width))
    p = k/width
    return k, p*c, binary(p)+p*log2(width)


def witness(n, target):
    m = n-1
    w = max(states(n, target), ceil(sqrt(S*m*log(S*m))))
    w += w%2
    return (w, *gated(n, target, w))
