"""Cyclic threshold experiments with 29 or 37 ordered comparisons."""
from fractions import Fraction as F

N, M = 29, 14


def ranks(start, stride):
    if not 0 <= start < N or not 1 <= stride <= M:
        raise ValueError("invalid start or stride")
    order = [0] * N
    for rank in range(N):
        order[(start + rank*stride) % N] = rank
    return order


def observe(p, offset, start):
    """Use independent uniform start and offset for the statistical guarantee."""
    p, offset = F(p), F(offset)
    if not 0 <= offset < 1 or not 0 <= p <= 1:
        raise ValueError("outside the normalized domain")
    order = ranks(start, 1 + int(M*offset))
    return sum(1 << i for i, j in enumerate(order) if j+offset < N*p)


def decode(mask):
    """Return count, zero-based offset bin and the normalized estimate."""
    k = mask.bit_count()
    if not 0 <= mask < 1 << N or not 2 <= k <= N-2:
        raise ValueError("record cannot identify a stride")
    for d in range(1, M+1):
        shifted = (mask << d) | (mask >> (N-d))
        if (mask & shifted).bit_count() == k-1:
            return k, d-1, (k + F(2*d-1, 2*M) - F(1, 2))/N
    raise ValueError("record is not a cyclic interval")


def _runs(start, stride, margin, size=N):
    word = 0
    for k in range(1, size-margin+1):
        word |= 1 << ((start+(k-1)*stride) % size)
        if k >= margin:
            yield k, word


def separation(margin):
    """Minimum cross-tag Hamming distance and a pair attaining it."""
    if not 2 <= margin <= M:
        raise ValueError("invalid clean count margin")
    # Translate and rescale modulo the prime N to normalize the first run.
    # Negating the second stride just reverses its run from another start.
    return min(((x ^ y).bit_count(), x, y)
               for _, x in _runs(0, 1, margin)
               for d in range(2, M+1) for start in range(N)
               for _, y in _runs(start, d, margin))


def candidates(mask, *, erased=0, flips=0, margin=9):
    """All feasible (count, offset bin) pairs. Bits set in erased are unread."""
    if (not 0 <= mask < 1 << N or not 0 <= erased < 1 << N
            or not 0 <= flips <= N or not 2 <= margin <= M):
        raise ValueError("invalid observation or budget")
    return {(k, d-1) for d in range(1, M+1) for start in range(N)
            for k, clean in _runs(start, d, margin)
            if ((mask ^ clean) & ~erased).bit_count() <= flips}


def protected_tag(mask, *, erased=0, flips=0, margin=9):
    """Return the unique compatible bin, otherwise report ambiguity or inconsistency."""
    options = candidates(mask, erased=erased, flips=flips, margin=margin)
    tags = {d for _, d in options}
    if not tags:
        raise ValueError("no compatible clean record")
    if len(tags) > 1:
        raise ValueError("ambiguous offset")
    return tags.pop()


THREE_FLIP_RADIUS = F(87, 13)


def waveform_batch(amplitude, offset, start, radius=THREE_FLIP_RADIUS):
    """Dyadic waveform sample. Decode with protected_tag(..., margin=8, flips=3)."""
    x, r = F(amplitude), F(radius)
    if not 0 <= x <= 3 or r < THREE_FLIP_RADIUS:
        raise ValueError("outside certified three-flip regime")
    return observe((r+x)/(2*r), offset, start)


PEAK_RADIUS = F(29, 7)


def peak_batch(amplitude, offset, start):
    """Binary peak experiment with three-flip correction for the signal."""
    if amplitude not in (1, 3):
        raise ValueError("requires an endpoint amplitude")
    return observe((PEAK_RADIUS+amplitude)/(2*PEAK_RADIUS), offset, start)


def peak_decode(mask):
    """Assumes a peak_batch record with at most three flips."""
    if not 0 <= mask < 1 << N:
        raise ValueError("invalid record")
    k = mask.bit_count()
    if not 15 <= k <= 28:
        raise ValueError("incompatible with the two peaks and damage budget")
    return 3 if k >= 22 else 1


def joint_batch(amplitude, offset, start):
    """37 probes at radius 37/7. Use uniform independent start and offset."""
    x, u = F(amplitude), F(offset)
    if not 0 <= x <= 3 or not 0 <= u < 1 or not 0 <= start < 37:
        raise ValueError("invalid amplitude, offset or start")
    stride = 1 + int(18*u)
    return sum(1 << ((start+j*stride) % 37) for j in range(37)
               if j+u < (37+7*x)/2)


def joint_decode(mask, *, binary_peak=False):
    """Return (tag, peak or None) assuming no more than three flips.

    Set binary_peak only when the input is known to be 1 or 3.
    """
    if not 0 <= mask < 1 << 37:
        raise ValueError("invalid record")
    count = mask.bit_count()
    for d in range(1, 19):
        for r in range(37):
            for k, clean in _runs(r, d, 8, 37):
                if k < 18 or abs(count-k) > 3 or (binary_peak and k not in (22, 29)):
                    continue
                if (mask ^ clean).bit_count() <= 3:
                    return d-1, (3 if count >= 26 else 1) if binary_peak else None
    raise ValueError("no compatible record")


def _permute(word, power):
    if not 0 <= word < 1 << 37:
        raise ValueError("expected a 37-slot word")
    return sum(1 << pow(i, power, 37) for i in range(37) if word >> i & 1)


def timed_batch(amplitude, offset, start):
    """Send logical slot i at physical slot i^7 mod 37, earliest bit first."""
    return _permute(joint_batch(amplitude, offset, start), 7)


def _drop(word, i):
    return (word & ((1 << i)-1)) | ((word >> (i+1)) << i)


def _deletion_records(power):
    for d in range(1, 19):
        for start in range(37):
            for k, clean in _runs(start, d, 8, 37):
                if k >= 18:
                    physical = _permute(clean, power)
                    for i in range(37):
                        yield _drop(physical, i), d-1, k


def timed_decode(mask, length, *, binary_peak=False):
    """Accept either 37 slots with <=3 flips or 36 with one deletion alone."""
    if length == 37:
        return joint_decode(_permute(mask, 31), binary_peak=binary_peak)
    if length != 36 or not 0 <= mask < 1 << 36:
        raise ValueError("expected an explicit length of 36 or 37")
    options = {(tag, k if binary_peak else None)
               for word, tag, k in _deletion_records(7)
               if word == mask and (not binary_peak or k in (22, 29))}
    if len(options) != 1:
        raise ValueError("inconsistent or ambiguous deletion record")
    tag, k = options.pop()
    return tag, {None: None, 22: 1, 29: 3}[k]
