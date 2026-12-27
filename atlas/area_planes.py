"""Two state-only instruments for the same signed-area lamp.

Words contain (plane, compass direction) pairs. Neither instrument sees
the position of the walker or a signal that the walker has come home.
"""


def read(word, modulus, start):
    """One horizontal residue per plane and a common phase."""
    if type(modulus) is not int or modulus < 1:
        raise ValueError("expected a positive modulus")
    *x, phase = start
    for i, move in word:
        if not 0 <= i < len(x):
            raise ValueError("unknown plane")
        if move in ("E", "W"):
            x[i] = (x[i] + (1 if move == "E" else -1)) % modulus
        elif move in ("N", "S"):
            phase = (phase + (x[i] if move == "N" else -x[i])) % modulus
        else:
            raise ValueError("unknown move")
    return (*x, phase)


def split_four(word, start):
    """At modulus four keep two parities per plane and one adjusted phase.

    For walks from zero the last entry tracks
    area - sum_i 2 floor(x_i/2) y_i modulo four.
    """
    *bits, phase = start
    if len(bits) % 2 or any(b not in (0, 1) for b in bits):
        raise ValueError("expected pairs of parities")
    for i, move in word:
        if not 0 <= 2*i < len(bits):
            raise ValueError("unknown plane")
        x, y = bits[2*i:2*i+2]
        if move in ("E", "W"):
            if (move == "E") == bool(x):
                phase = (phase + 2*y) % 4
            bits[2*i] ^= 1
        elif move in ("N", "S"):
            phase = (phase + (x if move == "N" else -x)) % 4
            bits[2*i+1] ^= 1
        else:
            raise ValueError("unknown move")
    return (*bits, phase)
