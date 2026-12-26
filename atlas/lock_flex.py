"""Variable-length frames. The digit after the header adds 4, 5 or 6 ticks."""
from atlas import lock_frame as fixed


def frame(n, ranks, slip):
    if slip not in (-1, 0, 1):
        raise ValueError("expected a single-tick adjustment")
    bits = fixed.frame(n, ranks)
    p = len(fixed.header(n))
    return bits[:p]+'0'+'1'*(4+slip)+bits[p:]


def read(bits, n, chunks):
    size = fixed.length(n, chunks)
    h = fixed.header(n)
    needle = fixed.SEP + fixed.ZERO*(n//3+1) + fixed.THREE + '0'
    if set(bits)-{'0', '1'} or (needle in bits) == (needle[::-1] in bits):
        raise ValueError("missing or inconsistent marker")
    backward = needle[::-1] in bits
    if backward:
        bits = bits[::-1]
    start = bits.index(needle)
    records = []
    while start+size+4 <= len(bits):
        p = start+len(h)
        end = bits.find('0', p+1)
        if bits[p] != '0' or end-p not in (4, 5, 6):
            raise ValueError("invalid duration digit")
        stop = start+size+end-p
        if stop > len(bits):
            break
        direction, rows = fixed.read(bits[start:p]+bits[end:stop], n, chunks)
        if direction != 'forward' or len(rows) != 1:
            raise ValueError("invalid frame")
        records.append((start, rows[0][1], end-p-5))
        start = stop
    return ('reverse' if backward else 'forward'), records
