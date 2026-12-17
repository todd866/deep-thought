"""Worst-direction precision for predetermined record schedules, per column."""
from fractions import Fraction as F

# Order L+, L-, R+, R-. Codes map these four events to recorded symbols.
FULL = ((0, 1, 2, 3),)
TERNARY = ((0, 1, 2, 2), (2, 2, 0, 1))
BINARY = tuple(tuple(int(j == k) for j in range(4)) for k in range(4))
MIDDLE = ((1, 0, 1, 0), (0, 1, 1, 0))


def event(row, col, alice, bob):
    """Canonical corner of the likelihood square for informative rows."""
    if row not in (1, 2):
        raise ValueError("only rows 1 and 2 carry overlap information")
    u, v = alice[col]*bob[1], alice[col]*bob[2]
    return 2*int(u == v) + int((u if row == 1 else v) < 0)


def information(left, right, schedule):
    """Mean Fisher entries LL, LR, RR with known code index and equal use."""
    if not schedule or max(abs(left), abs(right)) >= 1:
        raise ValueError("require a nonempty schedule and interior overlaps")
    mass = (1+F(left), 1-F(left), 1+F(right), 1-F(right))
    total = [F(0)]*3
    for code in schedule:
        if len(code) != 4:
            raise ValueError("one output per corner required")
        for symbol in set(code):
            use = [int(z == symbol) for z in code]
            a, b = use[0]-use[1], use[2]-use[3]
            weight = 1/(4*sum(x*y for x, y in zip(use, mass)))
            for k, val in enumerate((a*a, a*b, b*b)):
                total[k] += val*weight
    return tuple(x/len(schedule) for x in total)


def retained(x):
    """Fraction of full information in coordinate x for the binary cycle."""
    x = F(x)
    if abs(x) >= 1:
        raise ValueError("interior coordinate required")
    return (3-x*x)/(9-x*x)
