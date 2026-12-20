"""Exact prefix sweep for repeated quadratic blocks, using their closed forms."""
from fractions import Fraction as Q


def sweep():
    # Report total parameter dimensions D = n + 2, starting with the same xy plane.
    for d in (2, 3, 4, 5, 100, 1000, 2049, 2050, 2051, 3073, 1048576):
        n = d - 2
        # saddle b=1/32, bowl a=c=1/32 with all other coefficients zero
        step = Q(1, 2048)
        yield d, 1 - n * step, 1 + n * step, 1, 1 - (n % 2) * step


if __name__ == "__main__":
    print("dimensions,saddle,bowl,independent,alternating")
    for row in sweep():
        print(*row, sep=",")
