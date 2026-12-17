"""Exact prefix probabilities for the stopped fair-bit witness law."""
from fractions import Fraction as F


def entropy(k):
    if type(k) is not int or k < 0:
        raise ValueError("nonnegative integer horizon required")
    if k == 0:
        return F(0)
    r = (k-1).bit_length()
    return F(r,2)+F(k,2**r)


def prefixes(k):
    """Small horizons only. After stopping, choose the zero-padded witness."""
    if type(k) is not int or k < 0:
        raise ValueError("nonnegative integer horizon required")

    def visit(word, stop):
        if len(word) == k or len(word) == stop:
            yield word.ljust(k,"0"), F(1,2**len(word))
            return
        for bit in "01":
            deadline = 2**len(word) if stop is None and bit == "0" else stop
            yield from visit(word+bit,deadline)
    yield from visit("",None)
