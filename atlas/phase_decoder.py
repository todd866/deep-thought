"""Backwards first-harmonic decoder for equal-bin streaming machines."""
from cmath import exp
from math import pi
from atlas.stream_reader import retention


def decode(transitions, terminal):
    """Matrices map (state, bin) to state. Bin zero is centred at angle zero.
    terminal[s] is the normalised first Fourier coefficient of the last sign.
    """
    tables = [terminal]
    for step in reversed(transitions):
        prev = {}
        for state, row in step.items():
            w = len(row)
            prev[state] = retention(w)*sum(
                tables[-1][dest]*exp(-2j*pi*k/w) for k,dest in enumerate(row))/w
        tables.append(prev)
    return tables[::-1]


def rotated_error(before, after, digit, width):
    """Exact mean squared step error averaged over the indicated cell."""
    phase = exp(2j*pi*digit/width)
    return (abs(before)**2 + abs(after)**2
            - 2*retention(width)*(phase*before*after.conjugate()).real)
