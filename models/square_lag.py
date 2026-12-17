"""Finite count certificate for the signed cross product at a quarter turn."""
from fractions import Fraction

from models.square_dwell import SCALE, lower_mass


def classify(n, k):
    """Return twice the estimated squared radius from k positive signs."""
    distance = 200*abs(2*k-n)
    return int(distance >= n) + int(distance >= 3*n)


def certificate(n=54000):
    result = []
    for label in range(3):
        # E[sign] = label/100 for the positive hidden sign.
        weights = lower_mass(n, Fraction(100+label, 200))
        result.append(Fraction(sum(w for k,w in enumerate(weights)
                                   if classify(n,k) == label), SCALE))
    return tuple(result)


if __name__ == "__main__":
    print([v*10000//1 for v in certificate()], "basis points (rounded down)")
