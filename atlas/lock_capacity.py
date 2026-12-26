"""Rank bounded lock runs with fixed three-bit counts, in lexicographic order."""
from math import comb


def count(n, total):
    """Coefficient of x^total in (1+x+x²+x³)^n."""
    if total < 0 or total > 3*n:
        return 0
    if n == 0:
        return 1
    total = min(total, 3*n-total)
    return sum((-1)**j * comb(n, j) * comb(total-4*j+n-1, n-1)
               for j in range(total//4+1))


def encode(n, rank):
    if n < 1 or not 0 <= rank < count(n, 2*n):
        raise ValueError("rank outside the block code")
    parts = []
    remaining = 2*n
    for left in reversed(range(n)):
        for d in range(4):
            size = count(left, remaining-d)
            if rank < size:
                parts.append('0'+'1'*(2+d))
                remaining -= d
                break
            rank -= size
    return ''.join(parts)


def decode(bits):
    if not bits.startswith('0') or set(bits)-{'0','1'}:
        raise ValueError("expected a binary block starting with zero")
    digits = [len(s)-2 for s in bits.split('0')[1:]]
    n = len(digits)
    if any(d not in range(4) for d in digits) or sum(digits) != 2*n:
        raise ValueError("invalid run lengths or total")
    remaining, rank = 2*n, 0
    for left, d in zip(reversed(range(n)), digits):
        rank += sum(count(left, remaining-i) for i in range(d))
        remaining -= d
    return rank
