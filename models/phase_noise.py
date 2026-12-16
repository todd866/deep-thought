"""Eight-tick identification with lag four and adversarial bounded errors."""
from fractions import Fraction as F

if __package__:
    from .phase_reset import A, B, C, dot
else:
    from phase_reset import A, B, C, dot

PAIRS = ((A, (-4, 5, -3, 2), B, (1, 1, 3, -2)),
         (A, (-3, 4, 0, -1), C, (0, 2, -3, 1)),
         (B, (1, 5, 2, 0), C, (-4, 1, -2, 0)))


def centered(x):
    return (x+F(1, 2))%1-F(1, 2)


def margins(menu):
    """Sharp radius and a center of a shortest arc covering sixfold pulses."""
    if 0 not in menu:
        raise ValueError("include silence")
    grid = sorted({(6*F(p))%1 for p in menu})
    gap, end = max((b-a, b) for a, b in zip(grid, grid[1:]+[grid[0]+1]))
    radius = (1-gap)/2
    return radius, (end+radius)%1


def command(menu, t, visible):
    if len(visible) != max(0, t-4) or not 1 <= t <= 8:
        raise ValueError("lag four required")
    if t != 6:
        return F(0)
    return max(menu, key=lambda p: abs(centered(3*(visible[0]-visible[1])-6*p)))


def residuals(rule, y, pulses):
    return tuple(y[i]-dot(rule, y[i-4:i])-pulses[i] for i in range(4, len(y)))


def sensor_weights(rule, weights):
    v = [0]*(len(weights)+4)
    for i, w in enumerate(weights):
        for j, a in enumerate(rule):
            v[i+j] -= a*w
        v[i+4] += w
    return tuple(v)


def bound(rule, weights, eta, delta):
    return eta*sum(map(abs, sensor_weights(rule, weights)))+delta*sum(map(abs, weights))


def decode(y, pulses, eta, delta):
    """Filter by weighted residuals. Unique under the sharp design condition."""
    if min(eta, delta) < 0 or len(y) != 8 or len(pulses) != 8:
        raise ValueError("expected eight readings and commands with nonnegative bounds")
    keep = {A, B, C}
    for left, u, right, v in PAIRS:
        for rule, weights in ((left, u), (right, v)):
            value = dot(weights, residuals(rule, y, pulses))
            if abs(centered(value)) > bound(rule, weights, eta, delta):
                keep.discard(rule)
    return keep


def common_record(menu, policy, eta, delta, first=F(1, 11)):
    """For any deterministic policy at or above threshold, return two realizations."""
    radius, center = margins(menu)
    budget = 54*eta+21*delta
    if min(eta, delta) < 0 or budget < radius:
        raise ValueError("below threshold or negative error")
    y, p = [F(first)%1], []

    def issue(t):
        value = F(policy(t, tuple(y[:max(t-4, 0)])))
        if value not in menu:
            raise ValueError("command outside menu")
        p.append(value)

    for t in range(1, 6):
        issue(t)
    y.append((y[0]+p[4]-center/3)%1)
    issue(6)
    gap = centered(center-6*p[5])
    scale = gap/F(budget) if budget else F(0)

    def errors(rule, weights):
        def part(w, limit):
            return ((w > 0)-(w < 0))*limit*scale
        sensor = tuple(part(w, eta) for w in sensor_weights(rule, weights))
        kicks = (F(0),)*4+tuple(part(w, delta) for w in weights)
        return sensor, kicks, residuals(rule, sensor, [-x for x in kicks])

    _, u, _, v = PAIRS[0]
    ea, da, ra = errors(A, u)
    eb, db, rb = errors(B, v)
    diff = tuple(b-a for a, b in zip(ra, rb))
    level = 3*(y[1]+p[5])+diff[0]-2*diff[1]+diff[2]-diff[3]+3*rb[1]
    y.extend(((level+diff[i])/3)%1 for i in range(2))
    issue(7)
    issue(8)
    for i in range(4):
        y.append((dot(B, y[-4:])+p[i+4]+rb[i])%1)

    def witness(rule, offset, sensor, kicks):
        x = tuple((r-offset-e)%1 for r, e in zip(y[:4], sensor[:4]))
        for t in range(3, -1, -1):
            x = ((x[-1]-p[t]-kicks[t]-dot(rule[1:], x[:3]))%1,)+x[:3]
        return rule, x, offset%1, sensor, kicks

    return tuple(y), tuple(p), (witness(A, level/3, ea, da), witness(B, F(0), eb, db))
