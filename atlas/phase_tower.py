"""Finite prefixes of the positive-index, zero-angle example."""
from atlas.lock_frame import frame, read


def level(j):
    if j < 1:
        raise ValueError("positive frame index required")
    return (j & -j).bit_length()-1


def selected(tags, j, i):
    """Uses no knowledge of the original frame number."""
    if i < 0 or j < 0:
        raise ValueError("negative index")
    return len({tags[j+(o << i)] for o in (1, 3, 5, 7)}) > 1


def wraps(p, visits):
    """floor(visits * fractional_part(log2 p)) with exact integer powers."""
    if p < 3 or visits < 0:
        raise ValueError("invalid frequency or visit count")
    return (p**visits).bit_length()-1-visits*(p.bit_length()-1)


def records(primes, payload):
    """One two-digit chunk for each of tag, wrap and ternary payload."""
    for j, value in enumerate(payload, 1):
        i = level(j)
        p = primes[i]
        t = j >> (i+1)
        yield frame(2, [i % 2, wraps(p, t+1)-wraps(p, t), value])


def channel(bits, i):
    """Return playback direction and events for frames with complete lookahead."""
    direction, rows = read(bits, 2, 3)
    tags = [r[0] for _, r in rows]
    return direction, [(start, r[1]) for j, (start, r) in enumerate(rows)
                       if j+(7 << i) < len(rows) and selected(tags, j, i)]
