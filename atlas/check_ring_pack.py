"""Exact finite circle placements and probe collision checks in turns."""
from fractions import Fraction
from itertools import combinations


def separation(points):
    ordered = sorted(points)
    return min(b-a for a,b in zip(ordered, ordered[1:]+[ordered[0]+1]))


if __name__ == "__main__":
    checked = 0
    for count in range(2, 7):
        # Three grid steps per optimal arc. Rotate one reading to zero.
        grid = 3*count
        peak = 0
        for tail in combinations(range(1, grid), count-1):
            points = [Fraction(i, grid) for i in (0, *tail)]
            peak = max(peak, separation(points))
            checked += 1
        assert peak == Fraction(1, count)
    for count in range(2, 101):
        weight = Fraction(1, 2*count)
        # Lifted initial vertices +j and -j on neighbouring sites.
        readings = [(j + weight*(-2*j)) % 1 for j in range(count)]
        assert separation(readings) == Fraction(1, count)
        mid = Fraction(1, 2*count)
        assert abs(readings[0]-mid) == abs(readings[-1]-mid) == mid
    print(checked, "placements and 99 exact probe thresholds passed")
