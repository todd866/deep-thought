"""One-sided veto test using exact bounds on twice optimal success minus one."""
from fractions import Fraction as F


def margin(dimensions, full, private, pairs, triples):
    """Negative excludes these dimensions. Triples and pairs are bounds, not data.

    full is a (lower, upper) pair. private and pairs are upper bounds for
    BCD and AB,AC,AD. triples are lower bounds for ACD,ABD,ABC.
    """
    if any(len(row) != 3 for row in (dimensions, pairs, triples)):
        raise ValueError("expected three readers besides A")
    if any(type(m) is not int or m < 2 for m in dimensions):
        raise ValueError("use integer dimensions of at least two")
    lo, hi = full
    if any(type(v) not in (int, F) or not 0 <= v <= 1
           for v in (lo, hi, private, *pairs, *triples)):
        raise ValueError("expected exact rational advantages in [0,1]")
    if not 0 < lo <= hi or max(triples) > hi:
        raise ValueError("inconsistent or zero full advantage")
    return swap_margin(dimensions, hi**2, min(private, hi)**2,
                       [min(x, hi)**2 for x in pairs], triples)


def swap_margin(dimensions, full_sq, private_sq, pair_sq, achieved):
    """J upper bounds and achieved triple advantage lower bounds, in raw units."""
    if any(len(row) != 3 for row in (dimensions, pair_sq, achieved)):
        raise ValueError("expected three readers besides A")
    if any(type(m) is not int or m < 2 for m in dimensions):
        raise ValueError("use integer dimensions of at least two")
    if any(type(v) not in (int, F) or not 0 <= v <= 1
           for v in (full_sq, private_sq, *pair_sq, *achieved)):
        raise ValueError("expected exact rational bounds in [0,1]")
    if full_sq == 0 or max(achieved)**2 > full_sq:
        raise ValueError("inconsistent or zero full squared distance")
    return ((4 - sum(F(1, m) for m in dimensions))*full_sq
            + private_sq + sum(pair_sq) - sum(x*x for x in achieved))


def mixed_margin(dimensions, full_upper, full_sq_lower, private_sq, pair_sq, achieved):
    """Mixed-output test. full_upper bounds trace distance, full_sq_lower bounds J."""
    if type(full_upper) not in (int, F) or not 0 < full_upper <= 1:
        raise ValueError("expected a positive rational trace distance bound")
    if type(full_sq_lower) not in (int, F) or not 0 <= full_sq_lower <= full_upper**2:
        raise ValueError("incompatible lower bound on full J")
    base = swap_margin(dimensions, full_upper**2, private_sq, pair_sq, achieved)
    return base + 4*(full_upper**2 - full_sq_lower)
