"""One-snapshot harmonic recovery. Floating-point illustration, not interval arithmetic."""
from math import cos, sin, pi, sqrt, fsum


def angles(speeds, weights, t, steps=48):
    """Weighted mean-field velocity Verlet."""
    h = t/steps
    a, v = [0.0]*len(speeds), list(speeds)
    for _ in range(steps):
        a = [x+h*u for x, u in zip(a, v)]
        c = 1+fsum(p*cos(x) for x, p in zip(a, weights))
        v = [u-h*c*sin(x) for u, x in zip(v, a)]
    return a  # initial acceleration zero, final half kick irrelevant to positions


def histogram(readings):
    k = len(readings)
    if k < 1:
        raise ValueError("need at least one harmonic")
    n = 2*k+2
    window = [sqrt(2/(k+2))*sin((j+1)*pi/(k+2)) for j in range(k+1)]
    coeff = [v*fsum(a*b for a, b in zip(window, window[l:]))
             for l, v in enumerate(readings, 1)]
    grid = [2*pi*j/n for j in range(k+2)]
    # Cumulative masses on the folded circle, excluding the last endpoint.
    raw = [(2*j+1 + 2*fsum(v*sin((j+.5)*2*pi*l/n)/sin(pi*l/n)
                            for l, v in enumerate(coeff, 1)))/n for j in range(k+1)]
    cdf = [0.] + sorted(min(1., max(0., v)) for v in raw) + [1.]
    return grid, [b-a for a, b in zip(cdf, cdf[1:])]


def recover(readings, t, cap, iterations=5, steps=48):
    if not (cap > 0 and 0 < t <= .5 and cap*t <= 1 and steps > 0 and iterations >= 0):
        raise ValueError("outside the short-time regime")
    y, weights = histogram(readings)
    x = [0.]*len(y)
    for _ in range(iterations):
        predicted = angles(x, weights, t, steps)
        x = [min(cap, max(0., u+(target-a)/t)) for u, target, a in zip(x, y, predicted)]
    return x, weights
