"""Exact travel budgets for orienting noisy line observations. Units are half-turns."""
from fractions import Fraction as F


def thresholds(error):
    e = F(error)
    if not 0 <= e < F(1, 4):
        raise ValueError("angular error must lie in [0, 1/4)")
    return F(1, 2)-e, F(1, 2)-2*e


def first_ambiguity(gaps, error):
    """Zero-based bad gap and symmetric witness magnitudes, or None."""
    first, later = thresholds(error)
    p = F(0)
    for i, d in enumerate(map(F, gaps)):
        if d < 0:
            raise ValueError("negative travel")
        if p+d >= first and d >= later:
            return i, min(p, F(error)), first
        p += d
    return None


def schedule(travel, error):
    """Fewest positive-length intervals to cover travel, including final read."""
    first, later = thresholds(error)
    length = F(travel)
    if length < 0:
        raise ValueError("negative travel")
    if not length:
        return ()
    n = max(1, (length-F(error))//later + 1)
    scale = length/(first+(n-1)*later)
    return (scale*first,) + (scale*later,)*(n-1)


def velocity_times(horizon, error):
    """Minimum online sample count for x(t)=vt, |v|<=1, with exact origin."""
    t = F(horizon)
    c, _ = thresholds(error)
    e = F(error)
    if t <= 0 or e == 0:
        raise ValueError("positive horizon and positive error required")
    ratio = c/e
    cap = c
    while cap <= t:
        cap *= ratio
    times = [t]
    while cap > c:
        cap /= ratio
        # The midpoint is strictly above the required predecessor and
        # strictly below the previous horizon cap, even at equality t=cap.
        t = (t/ratio+cap)/2
        times.append(t)
    return tuple(reversed(times))


def velocity_lift(samples, error):
    """Orient noisy wrapped readings at certified times. Assumes the motion model."""
    c, _ = thresholds(error)
    e = F(error)
    prev = lifted = F(0)
    out = []
    for time, reading in samples:
        t, y = F(time), F(reading)
        if t <= prev or not 0 <= y < 1:
            raise ValueError("need increasing positive times and readings in [0,1)")
        if t < c:
            prediction = F(0)
        elif prev and e*t < c*prev:
            prediction = lifted*t/prev
        else:
            raise ValueError("no uniform online guarantee for this gap")
        lifted = y + round(prediction-y)
        if abs(lifted-prediction) >= F(1, 2):
            raise ValueError("ambiguous reading")
        out.append(lifted)
        prev = t
    return tuple(out)


def drift_cap(previous, error, span):
    """Strict upper endpoint for the next online lift on the zero history."""
    s, d, e = F(previous), F(span), F(error)
    first, later = thresholds(e)
    if s < 0 or e == 0 or not 0 <= d <= 2:
        raise ValueError("require nonnegative time, positive error and span in [0,2]")
    return first if s < e else s + later/min(1, d + e/s)


def drift_schedule(horizon, error, span, quantum=F(1, 10**9)):
    """Optimal positive sampling ticks. Lower count bound also allows real times."""

    return _schedule(horizon, quantum, lambda s: drift_cap(s, error, span))


def _schedule(horizon, quantum, cap_at):
    from math import ceil
    t, tick = F(horizon), F(quantum)
    if t <= 0 or tick <= 0 or t % tick:
        raise ValueError("positive horizon must be on the positive clock grid")
    s = upper = F(0)
    times = []
    lower = 0
    while s < t:
        cap = cap_at(s)
        nxt = min(t, tick*(ceil(cap/tick)-1))
        if nxt <= s:
            raise ValueError("clock too coarse for a guaranteed next sample")
        times.append(nxt)
        s = nxt
        # Round the continuous supremum up, preserving strict inequality.
        if upper <= t:
            upper = tick*ceil(cap_at(upper)/tick)
            lower += 1
    return tuple(times), lower


def drift_lift(samples, error, span):
    """Lift at times meeting the uniform online bound. Does not validate the motion."""
    s = z = F(0)
    out = []
    for time, reading in samples:
        t, y = F(time), F(reading)
        if not s < t < drift_cap(s, error, span) or not 0 <= y < 1:
            raise ValueError("uncertified time or unwrapped input")
        if s < F(error):
            prediction = F(0)
        elif F(span) + F(error)/s >= 1:
            prediction = z
        else:
            prediction = z*t/s
        z = y + round(prediction-y)
        if abs(z-prediction) >= F(1, 2):
            raise ValueError("ambiguous reading")
        out.append(z)
        s = t
    return tuple(out)


def envelope_cap(previous, error, amplitude):
    """Strict next-time cap with bounded speed and |x(t)-vt| <= amplitude."""
    s, e, a = map(F, (previous, error, amplitude))
    c, gap = thresholds(e)
    if s < 0 or e == 0 or a < 0:
        raise ValueError("require nonnegative time and amplitude, positive error")
    return max(c, s+gap, (c-a)*s/(e+a))


def envelope_schedule(horizon, error, amplitude, quantum=F(1, 10**9)):
    return _schedule(horizon, quantum, lambda s: envelope_cap(s, error, amplitude))


def envelope_witness(previous, time, error, amplitude):
    """Return (middle angle, final angle, reference velocity) for a tie."""
    s, t, e = map(F, (previous, time, error))
    if t <= s or t < envelope_cap(s, e, amplitude):
        raise ValueError("need a later time at or beyond the cap")
    c = F(1, 2)-e
    y = min(e, c*s/t)
    return y, c, (c+y)/(s+t)
