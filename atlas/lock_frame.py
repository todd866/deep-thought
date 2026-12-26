"""Self-framed clean lock recordings. Both ends may be cut mid-message."""
from atlas.lock_capacity import encode, decode

SEP = '01111'  # digit 2
ZERO = '011'
THREE = '011111'


def header(n):
    if n < 1:
        raise ValueError("positive chunk size required")
    r = n//3+1
    return SEP + ZERO*r + THREE*(2*r)


def length(n, chunks):
    if chunks < 1:
        raise ValueError("positive chunk count required")
    return len(header(n))+5*(n+1)*chunks


def frame(n, ranks):
    if not ranks:
        raise ValueError("empty payload")
    return header(n)+''.join(encode(n, i)+SEP for i in ranks)


def read(bits, n, chunks):
    """Return direction and (start in forward-oriented clip, ranks) pairs."""
    size = length(n, chunks)
    h = header(n)
    needle = SEP + ZERO*(n//3+1) + THREE + '0'
    if set(bits)-{'0','1'}:
        raise ValueError("expected binary clip")
    forward, backward = needle in bits, needle[::-1] in bits
    if forward == backward:
        raise ValueError("absent or conflicting direction markers")
    if backward:
        bits = bits[::-1]
    start = bits.find(needle)
    records = []
    while start+size <= len(bits):
        if not bits.startswith(h, start):
            raise ValueError("invalid header")
        pos = start+len(h)
        ranks = []
        for _ in range(chunks):
            ranks.append(decode(bits[pos:pos+5*n]))
            pos += 5*n
            if not bits.startswith(SEP, pos):
                raise ValueError("invalid separator")
            pos += len(SEP)
        records.append((start, tuple(ranks)))
        start += size
    return ('forward' if forward else 'reverse'), records
