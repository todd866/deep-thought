"""Finite certificates for event tests with limited public random choices."""
from itertools import combinations_with_replacement, product

# A test and its complement are equivalent after swapping the two children.
TESTS = ((0,), (1,), (2,), (3,), (0, 2), (0, 3), (0, 1), ())
# A specified event vanishes first. Its opposite then has mass 1/2.
# The other two masses approach 0 and 1/2 in either order.
FACES = tuple((i, j) for i in range(4) for j in (i ^ 2, i ^ 3))


def profiles(depth):
    """Map limiting singleton counts in units 1/2^(depth-1) to one tree."""
    if depth == 0:
        return {(0,)*8: ""}
    children = profiles(depth-1)
    result = {}
    for test, subset in enumerate(TESTS):
        hits = [int(i ^ 1 in subset)+int(j in subset) for i, j in FACES]
        base = [(1 << (depth-1))*int(test == i) for i, _ in FACES]
        for yes, left in children.items():
            for no, right in children.items():
                key = tuple(b+h*y+(2-h)*n for b,h,y,n in zip(base,hits,yes,no))
                result[key] = str(test)+left+right
    return result


def certify(size, numerator, denominator, max_faces):
    """For each menu find a common average bounding every member's payoff."""
    vectors = profiles(2)
    maximal = [u for u in vectors if not any(
        u != v and all(a <= b for a, b in zip(u, v)) for v in vectors)]
    pending = list(combinations_with_replacement(maximal, size))
    for n in range(1, max_faces+1):
        for cols in combinations_with_replacement(range(8), n):
            pending = [menu for menu in pending if any(
                denominator*sum(t[i] for i in cols) > 4*n*numerator for t in menu)]
            if not pending:
                return n
    raise ValueError("unresolved menus", len(pending))


def hidden_law(l, r):
    """Unknown uniform starting target, two trials, sign switches after hits."""
    from fractions import Fraction as F
    z = F(l)**2+F(r)**2
    return {(1, 1): (2-z)/32, (1, 0): (6+z)/32,
            (0, 1): (6-z)/32, (0, 0): (18+z)/32}
