"""Order write-once snapshots encoded as nonnegative bit sets."""


def recover(records, blank=None):
    """Return indices under the spacing promise. A known blank fixes orientation."""
    if not records or any(x < 0 for x in records) or (blank is not None and blank < 0):
        raise ValueError("need nonnegative masks and at least one record")
    if blank is None:
        blank = max(records, key=lambda x: (records[0]^x).bit_count())
    scores = [(x^blank).bit_count() for x in records]
    if len(set(scores)) != len(scores):
        raise ValueError("tied scores violate the separation promise")
    return sorted(range(len(records)),key=scores.__getitem__)


def collision(e):
    """Rows indexed by labels A, B, C. Clean orders ABC and BAC."""
    if e < 1:
        raise ValueError("positive corruption budget required")
    mask = (1<<e)-1
    u,v,w,y = [(1<<(2*e))-1 << (2*e*i) for i in range(4)]
    y |= y << (2*e)
    first = (0,u|v,u|v|y)
    second = (v,u|v|w,v|y)
    observed = (v & (mask << (2*e)), u|v|(mask << (4*e)), mask|v|y)
    return first,second,observed


def exact_history(records):
    """Return a compatible order or None for distinct, noiseless snapshots."""
    if not records or any(x < 0 for x in records):
        raise ValueError("need nonnegative masks and at least one record")
    try:
        order = recover(records)
    except ValueError:
        return None
    rows = [records[i] for i in order]
    length = sum((x^y).bit_count() for x,y in zip(rows,rows[1:]))
    return order if length == (rows[0]^rows[-1]).bit_count() else None
