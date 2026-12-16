"""Lag-three one-bit controller and full-record decoder. Units are turns."""
from fractions import Fraction as F

if __package__:
    from .phase_cover import decode as candidates
    from .phase_windows import PAIRS, C, centered, dot, residuals
else:
    from phase_cover import decode as candidates
    from phase_windows import PAIRS, C, centered, dot, residuals

D = 37524
LIMIT = F(759,D)
CUT = F(-2292,D)


def signal(prefix):
    if len(prefix) != 6:
        raise ValueError("six readings required")
    return centered(prefix[5]-dot(C,prefix[1:5]))


def schedule(low):
    return (F(0),)*6 + tuple(F(x,3*D) for x in
                             (21252,31572,15340 if low else 15588)) + (F(0),)


def decode(readings, eta):
    r = signal(readings[:6])
    low = r > CUT
    pulses = schedule(low)
    keep = candidates(readings,eta,pulses)
    if C in keep:
        # The C side projects to -W e_C. Use the same errors for r.
        i,n,k = (2,(-7,2,3),94) if low else (1,(3,-5),62)
        v = PAIRS[i][3]
        errors = residuals(C,readings,pulses)
        p = [centered(dot(v,errors[j:j+len(v)])) for j in range(len(n))]
        if abs(r)>6*eta or abs(-dot(n,p)-r)>k*eta:
            keep.discard(C)
    return keep
