"""Exact mismatch-threshold verifier with a fixed mutable state budget."""


def schedule(n,e,width):
    """Yield (first count, last count, merge) after each reading."""
    if not 0 <= e < n or width < 2:
        raise ValueError("need 0 <= threshold < length and at least two states")
    if width < 1+min(e+1,n-e):
        raise ValueError("threshold cannot be decided within this width")
    lo = hi = 0
    for i in range(1,n+1):
        merge = hi-lo+1 == width
        if merge:
            lo,hi = max(0,e-(n-i)),min(i,e+1)
        else:
            hi += 1
        yield lo,hi,merge


def verify(bits,n,e,width):
    """Input is the mismatch stream. The schedule is fixed in advance."""
    state = last_lo = used = 0
    stream = iter(bits)
    for lo,hi,merge in schedule(n,e,width):
        bit = next(stream,None)
        if bit not in (0,1):
            raise ValueError("missing or invalid binary reading")
        if merge:
            state = min(hi,max(lo,last_lo+state+bit))-lo
            used += 1
        else:
            state = (state+bit)%width
        last_lo = lo
    if next(stream,stream) is not stream:
        raise ValueError("extra reading")
    return state+last_lo <= e,used
