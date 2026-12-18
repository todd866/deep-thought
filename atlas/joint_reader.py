"""Smooth collective contrast and bounds for adaptive binary transcripts."""
from math import cos, exp, log2, pi, sin


def signal(angle):
    return .9*(9*cos(angle)-cos(3*angle))/8


def joint_contrast():
    return .9*7/(3*pi)


def local_ceiling(n, bits):
    """Split leaves at volume n^(-n/2)."""
    if n < 2 or bits < 0:
        raise ValueError("invalid dimension or depth")
    small = 2**min(0., bits-n*log2(n)/2)
    return min(.9, .9*small+1.125*exp(-pi*pi/6))


def bins_contrast(n, bins):
    """Fixed offsets put the sum centres halfway between grid boundaries."""
    if bins < 4 or bins % 4:
        raise ValueError("need a positive multiple of four")
    x = pi/bins
    return .9*2/pi*(9/8*(sin(x)/x)**(n-1) + (sin(3*x)/(3*x))**(n-1)/24)


def protocol(n):
    per_angle = 3 + n.bit_length()//2
    if 2**(2*(per_angle-3)) < n:
        per_angle += 1
    return n*per_angle, bins_contrast(n, 2**per_angle)
