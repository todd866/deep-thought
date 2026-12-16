"""Exact identification with delayed access to earlier readings."""
from fractions import Fraction as F

if __package__:
    from .phase_reset import A, B, C, dot, fixed, resolution
else:
    from phase_reset import A, B, C, dot, fixed, resolution


def deadline(n, lag):
    """Pulse at t may use readings through t-lag. Decision sees the whole record."""
    k = resolution(n)
    if k == 1 or type(lag) is not int or lag < 1:
        raise ValueError("need positive integer lag and a pulse outside thirds")
    if lag <= 2:
        return 7
    if lag == 3 or (lag == 4 and k > 2):
        return 8
    return 9


def command(n, lag, t, visible):
    end = deadline(n, lag)
    if len(visible) != max(t-lag, 0) or not 1 <= t <= end:
        raise ValueError("unexpected reading history or tick")
    if end == 9:
        return fixed(n)[t-1]
    if end == 7 and t in (5, 6):
        a, b, c = visible[t-5:t-2]
        check = a+b-2*c
    elif end == 8 and t == 6:
        a, b = visible[:2]
        check = b-visible[2] if lag == 3 else a-b
    else:
        return F(0)
    return F(0) if (3*check)%1 else F(1, n)


def run(rule, start, offset, n, lag):
    x, y, pulses = tuple(start), [], []
    if rule not in (A, B, C) or len(x) != 4:
        raise ValueError("unknown rule or wrong width")
    for t in range(1, deadline(n, lag)+1):
        p = command(n, lag, t, y[:max(0, t-lag)])
        x = x[1:]+((dot(rule, x)+p)%1,)
        y.append((x[-1]+offset)%1)
        pulses.append(p)
    return tuple(y), tuple(pulses)


def invert(rule, prefix, offset, pulses):
    x = tuple((r-offset)%1 for r in prefix)
    for p in reversed(pulses[:4]):
        x = ((x[-1]-p-dot(rule[1:], x[:3]))%1,)+x[:3]
    return x


def ambiguous(n, lag, policy, a=F(1, 7), b=F(1, 11)):
    """Build A and B starts and offsets agreeing one tick short for any policy."""
    end = deadline(n, lag)-1

    def pulse(t, visible):
        p = F(policy(t, tuple(visible[:max(0, t-lag)])))
        if (n*p)%1:
            raise ValueError("pulse outside menu")
        return p

    if end == 6:
        c = F(0)
    elif end == 7:
        c = (a+b+pulse(5, [a, b]))/2
    else:
        p = pulse(5, [a])
        if lag == 4:
            b = (a+p)%1
            q = pulse(6, [a, b])
        else:
            q = pulse(6, [a])
            b = (a+p-2*q)%1
        c = (b+q)%1
    y = [a, b, c, c]
    pulses = []
    for t in range(1, end+1):
        p = pulse(t, y)
        pulses.append(p)
        if t >= 5:
            y.append((dot(B, y[-4:])+p)%1)
    return tuple(y), tuple(pulses), ((A, invert(A, y[:4], c, pulses), c),
                                    (B, invert(B, y[:4], 0, pulses), F(0)))
