"""Fixed experiments for identifying rules on nine or more ticks."""
from fractions import Fraction as F

if __package__:
    from .phase_noise import A, B, C, bound, centered, dot, residuals, sensor_weights
else:
    from phase_noise import A, B, C, bound, centered, dot, residuals, sensor_weights

PAIRS = ((A, (-1, -1, 2, -1, 1), B, (1, 1, 1, 1, -1)),
         (A, (-1, -1, -1, 2, 1), C, (1, 1, 1, 1, -1)),
         (B, (-1, -2, -3, -1), C, (1, 2, 0, 1)))


def nine(menu):
    p = max(map(F, menu), key=lambda x: abs(centered(3*x)))
    return (F(0),)*6+(p, p, F(0))


def collision(pulses, eta, delta):
    """Two realizations of one nine-tick record for a predetermined schedule."""
    budget = 36*eta+11*delta
    if len(pulses) != 9 or min(eta, delta) < 0 or abs(centered(3*pulses[7])) > budget:
        raise ValueError("require nine pulses inside the AC collision bound")
    scale = centered(-3*pulses[7])/F(budget) if budget else F(0)

    def errors(rule, weights):
        def part(w, limit):
            return ((w > 0)-(w < 0))*limit*scale
        sensor = tuple(part(w, eta) for w in sensor_weights(rule, weights))
        kicks = (F(0),)*4+tuple(part(w, delta) for w in weights)
        return sensor, kicks, residuals(rule, sensor, [-x for x in kicks])

    _, u, _, v = PAIRS[1]
    ea, da, ra = errors(A, u)
    ec, dc, rc = errors(C, v)
    y = [F(0)]*3+[((b-a)/3)%1 for a, b in zip(ra, rc)]
    # Pick the lift of y4 making C's eighth update exact.
    y[3] = (y[7]-dot(C[1:], y[4:7])-pulses[7]-rc[3])%1
    for t in (6, 5, 4):
        y[t-4] = (y[t]-dot(C[1:], y[t-3:t])-pulses[t]-rc[t-4])%1
    y.append((dot(C, y[4:8])+pulses[8]+rc[4])%1)

    def witness(rule, sensor, kicks):
        x = tuple((r-e)%1 for r, e in zip(y[:4], sensor[:4]))
        for t in range(3, -1, -1):
            x = ((x[-1]-pulses[t]-kicks[t]-dot(rule[1:], x[:3]))%1,)+x[:3]
        return rule, x, sensor, kicks

    return tuple(y), (witness(A, ea, da), witness(C, ec, dc))


def combined(weights, m, alternating):
    """Sum m shifted copies of a row, optionally alternating signs."""
    return tuple(sum(w*(-1 if alternating and (i-j)%2 else 1)
                     for j, w in enumerate(weights) if 0 <= i-j < m)
                 for i in range(m+len(weights)-1))


def cost(pair, m, eta, delta, alternate=True):
    left, u, right, v = PAIRS[pair]
    return sum(bound(rule, combined(w, m, alternate and pair == 2), eta, delta)
               for rule, w in ((left, u), (right, v)))


def blocks(p, m, alternate=True):
    if m < 1:
        raise ValueError("need at least one window")
    if not alternate:
        return (F(0),)*6+(p,)*(m+1)+(F(0),)
    return (F(0),)*6+(p,)*(m+1)+tuple((-1)**j*p for j in range(m))+(F(0),)


def guaranteed(p, m, eta, delta, alternate=True):
    a = 3*p
    return (m >= 1 and 0 <= eta and 0 <= delta < p <= F(1, 14)
            and a+36*eta+11*delta < 1
            and all(cost(i, m, eta, delta, alternate) < m*a for i in range(3)))


def decode(y, pulses, eta, delta, m=None, alternate=True):
    """Single-window decoder, or m-window decoder with the blocks schedule."""
    length = 9 if m is None else (2*m+8 if alternate else m+8)
    if min(eta, delta) < 0 or len(y) != len(pulses) or len(y) != length or (m is not None and m < 1):
        raise ValueError("wrong record length or negative bounds")
    keep = {A, B, C}
    for i, (left, u, right, v) in enumerate(PAIRS):
        signed = alternate and i == 2
        start = m+1 if signed and m is not None else 0
        for rule, weights in ((left, u), (right, v)):
            if m is not None and bound(rule, weights, eta, delta) >= F(1, 2):
                raise ValueError("individual projection could wrap")
            r = residuals(rule, y, pulses)
            total = F(0)
            for j in range(m or 1):
                value = centered(dot(weights, r[start+j:start+j+len(weights)]))
                if abs(value) > bound(rule, weights, eta, delta):
                    keep.discard(rule)
                total += -value if signed and j%2 else value
            if abs(total) > bound(rule, combined(weights, m or 1, signed), eta, delta):
                keep.discard(rule)
    return keep
