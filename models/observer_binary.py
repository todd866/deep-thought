"""Adaptive amplitude comparisons on a stable harmonic cube. Decimal simulation."""
from decimal import Decimal as D, localcontext


def query_counts(m):
    if type(m) is not int or m < 0:
        raise ValueError("precision must be a nonnegative integer")
    extra = (32*(m+1)-1).bit_length()
    return tuple(2*(m-i)+extra for i in range(m+1))


def observe(m, ask):
    """ask(i,h) reports amplitude >= h at phase i. Return bits and scaled c_j."""
    return _observe(m, ask, query_counts(m), 3*(m+1)*4**m)


def _observe(m, ask, counts, denominator):
    with localcontext() as ctx:
        ctx.prec = 2*m+40
        error = D(1)/denominator
        sine, cosine = [D(1)], D(0)
        record, signed, output = [], [], []
        previous = D(0)
        for i, count in enumerate(counts):
            bound = D(4)**(-i)
            if i:
                cosine = ((1+cosine)/2).sqrt()
                sine.append(sine[-1]/(2*cosine))
                carrier = cosine
                offset = 2+output[0]*cosine
                center = previous/2 + sum(
                    d*(sine[i-j]-sine[i-j-1]/2)
                    for j,d in enumerate(signed,1))
                radius = bound+error
            else:
                carrier, offset, center, radius = D(1), D(2), D(0), bound
            estimate = center
            for _ in range(count):
                bit = ask(i, carrier*(offset+estimate))
                if type(bit) is not bool:
                    raise TypeError("one Boolean required")
                record.append(bit)
                radius /= 2
                estimate += radius if bit else -radius
            d = estimate-center
            if i:
                signed.append(d)
                previous = estimate
            c = -d if i == 1 else d
            output.append(max(-bound,min(bound,c)))
        return tuple(record), tuple(output)


def replay(m, record):
    if len(record) != sum(query_counts(m)):
        raise ValueError("wrong record length")
    bits = iter(record)
    return observe(m, lambda i,h: next(bits))[1]


def record_lower(m):
    """Necessary fixed bits, combining separated codes and tail volume."""
    from math import factorial
    if type(m) is not int or m < 0:
        raise ValueError("precision must be a nonnegative integer")
    d = max(0, m-2)
    extra = (factorial(d)-1).bit_length()-2*d
    return m*(m-1)+max(0, extra)


def fractional_bits(m):
    """Dyadic threshold spacing at most E/1024. Reserve half for rounding."""
    query_counts(m)
    return 2*m+(3072*(m+1)-1).bit_length()


def observe_grid(m, ask):
    """ask(phase_in_turns, threshold) takes two exact dyadic Fractions."""
    from fractions import Fraction as F
    scale = 1 << fractional_bits(m)

    def quantized(i, threshold):
        phase = F(1,4) + (F(1, 2**(i+2)) if i else 0)
        return ask(phase, F(round(F(threshold)*scale), scale))

    return observe(m, quantized)
