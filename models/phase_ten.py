"""Ten-tick fixed protocol, exact commands, bounded reading errors."""
from fractions import Fraction as F

if __package__:
    from .phase_windows import A, B, C, PAIRS, bound, centered, dot, residuals
else:
    from phase_windows import A, B, C, PAIRS, bound, centered, dot, residuals


def schedule(p=F(4, 39)):
    if not 0 < p <= F(4, 39):
        raise ValueError("require 0 < p <= 4/39")
    return (F(0),)*6+(p, p, -p, F(0))


def decode(y, eta, p=F(4, 39)):
    if len(y) != 10 or not 0 <= eta < F(1, 36):
        raise ValueError("expected ten readings and individual projections below half a turn")
    pulses = schedule(p)
    keep = {A, B, C}
    for i, (left, u, right, v) in enumerate(PAIRS):
        start, sign = [(0, 1), (0, -1), (1, -1)][i]
        for rule, w in ((left, u), (right, v)):
            r = residuals(rule, y, pulses)
            first = centered(dot(w, r[start:start+len(w)]))
            second = centered(dot(w, r[start+1:start+1+len(w)]))
            combo = tuple(a+sign*b for a, b in zip((*w, 0), (0, *w)))
            if (max(abs(first), abs(second)) > bound(rule, w, eta, 0)
                    or abs(first+sign*second) > bound(rule, combo, eta, 0)):
                keep.discard(rule)
    return keep


def collision(p=F(4, 39)):
    """Both starts and sensor error lists for the equality case."""
    schedule(p)  # Validate the parameter.
    unit = F(p)/16
    def scaled(values):
        return tuple(i*unit for i in values)
    errors = scaled((-3, -3, -3, -3, 3, 3, 3, 3, 3, -3))
    a = scaled((-32, 20, -8, 8))
    b = scaled((-338, 146, -74, 26))
    record = scaled((-15, 5, -7, -3, -5, -1, 3, 7, -21, -27))
    return tuple(x%1 for x in record), ((A, a, errors), (B, b, tuple(-e for e in errors)))
