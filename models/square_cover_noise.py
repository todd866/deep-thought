"""Conditional recovery for labeled square-cover scores with bounded errors."""
from math import isfinite, sqrt
from models.square_matching import dot, unit


def bounded_lift(scores, d, a, epsilon):
    """Recover a line within arcsin(1/4), assuming the stated score error.

    The tolerance is a model promise. This does not test model membership.
    Use adequate arithmetic precision relative to epsilon.
    """
    if d < 2 or not 0 < a <= 1/16 or not 0 <= epsilon <= a/(5000*d):
        raise ValueError("outside the uniform recovery regime")

    def cosine(i, j):
        f = scores[i, j]
        if not isfinite(f):
            raise ValueError("nonfinite observation")
        z = min(sqrt(1+min(.6, 10*a)), max(1., 8*(f-.5)-sqrt(2)))
        return sqrt(1-(z*z-1)**2)

    def column(i):
        j = d+2+i
        scale = sqrt(1+a*a)/cosine(0, j)
        return tuple(float(i == k) - (scale*cosine(2+k, j)-1)/(a*a)
                     for k in range(d))

    best = max(map(column, range(d)), key=lambda v: dot(v,v))
    if dot(best,best) < .63/d:
        raise ValueError("column too small for promised accuracy")
    return unit(best)
