"""Exact integer checks for signed cycles, including off-design probes."""
from math import gcd


def block(y: tuple[int, ...], bit: bool) -> tuple[int, ...]:
    """Apply the integer matrix to rates or to grid numerators."""
    if not y:
        raise ValueError("empty cycle")
    successor = y[1:] + (y[0] if bit else -y[0],)
    return tuple(2 * a - b for a, b in zip(y, successor))


def grid(y: tuple[int, ...], bit: bool, denominator: int) -> tuple[int, ...]:
    """Return the output numerators modulo a common positive denominator."""
    if denominator < 1:
        raise ValueError("nonpositive denominator")
    return tuple(v % denominator for v in block(y, bit))


def kernel_size(p: int, bit: bool, q: int) -> int:
    """Count solutions modulo 2^q - 1, including zero, for a length-p block."""
    if p < 1 or q < 2:
        raise ValueError("expected p >= 1 and q >= 2")
    # Each y_i = 2^i y_0 is forced. Closure requires (2^p - sign)y_0 = 0.
    # Exactly gcd(coefficient, modulus) residues solve this, even for composite moduli.
    return gcd(2**p - (1 if bit else -1), 2**q - 1)


if __name__ == "__main__":
    probes = (2, 3, 5, 7, 11)
    print("length", "bit", *(f"q={q}" for q in probes), sep="\t")
    for p in (3, 5, 7, 9, 11):
        for bit in (True, False):
            print(p, bit, *(kernel_size(p, bit, q) for q in probes), sep="\t")
