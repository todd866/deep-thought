"""Certified grid reconstruction from equally spaced gain samples (exact rationals)."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, factorial


@dataclass(frozen=True)
class Ball:
    mid: Q
    rad: Q = Q(0)

    def __add__(self, other):
        b = ball(other)
        return Ball(self.mid+b.mid, self.rad+b.rad)

    __radd__ = __add__

    def __mul__(self, other):
        b = ball(other)
        return Ball(self.mid*b.mid, abs(self.mid)*b.rad + abs(b.mid)*self.rad + self.rad*b.rad)

    __rmul__ = __mul__


def ball(x):
    return x if isinstance(x, Ball) else Ball(Q(x))


def poly_sum(terms, degree):
    out = [ball(0)]*(degree+1)
    for scalar, left, right in terms:
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                out[i+j] += scalar*a*b
    return out


def invert(c, cap):
    """Input c[k] encloses C^(2k)(0). Return moments of (speed/cap)^2."""
    cap = Q(cap)
    u, w, r, moments = [[1]], [[0, 1]], [], [ball(1)]
    for k in range(len(c)-1):
        r.append(poly_sum(((-comb(2*k, 2*j), u[j], u[k-j]) for j in range(k+1)), k))
        if k == 0:
            r[0][0] += 1
        terms = []
        for j in range(k+1):
            b = comb(2*k, 2*j)
            terms.extend([(b*c[j], [1], r[k-j]), (-b, w[j], u[k-j])])
        row = poly_sum(terms, k+1)
        u.append(row)
        sign = (-1)**(k+1)
        assert row[-1] == ball(sign)
        lower = sum(a*m for a, m in zip(row[:-1], moments))
        moments.append(sign*(c[k+1] + (-1)*lower))
        w.append(poly_sum(((2*comb(2*k+1, 2*j)*c[j], [1], u[k+1-j])
                           for j in range(k+1)), k+1))
    return [m*cap**(-2*j) for j, m in enumerate(moments)]


def reconstruct(samples, step, error, cap):
    """Return grid masses and upper bound on TV from the ideal binomial grid."""
    h, e, b = map(Q, (step, error, cap))
    if len(samples) < 3 or len(samples)%2 == 0 or h <= 0 or e < 0 or b <= 0:
        raise ValueError("need 2K+1 samples, K>=1, positive step and cap, nonnegative error")
    k = len(samples)//2
    scale = 2+b+4*k*h
    c = [ball(2)]
    for r in range(2, 2*k+1, 2):
        diff = sum((-1)**j*comb(r, j)*Q(samples[j]) for j in range(r+1))
        radius = 2**r*e/h**r + r*h*factorial(r+1)*scale**(r+2)
        c.append(Ball(diff/h**r, radius))
    moments = invert(c, b)
    raw = [comb(k, j)*sum((-1)**l*comb(k-j, l)*moments[j+l]
                           for l in range(k-j+1)) for j in range(k+1)]
    weights = [max(Q(0), a.mid) for a in raw]
    total = sum(weights)
    return [x/total for x in weights], min(Q(1), sum(a.rad for a in raw)/2)
