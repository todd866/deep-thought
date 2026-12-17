"""Short adaptive recordings of L+, L-, R+, R- events."""
from fractions import Fraction as F
from itertools import product


def update(target, answer):
    """Switch the target sign after a hit, retaining the coordinate."""
    if target not in range(4) or answer not in (0, 1):
        raise ValueError("expected an event index and a binary answer")
    return target ^ answer


def switch_fraction(n, x):
    if not isinstance(n, int) or n < 1 or abs(x) >= 1:
        raise ValueError("require a positive horizon and an interior overlap")
    beta = 1 - 2*(1-F(1, 2**n))/n
    z = F(x)**2
    return (3-z+2*beta*z)/(9-z)


def two_trial_bound():
    """Exact average rare-event payoff over the four limiting preparations."""
    codes = list(product((0, 1), repeat=4))
    def isolated(code, z):
        return int(code.count(code[z]) == 1)
    best = 0
    for first, no, yes in product(codes, repeat=3):
        total = 0
        for z in range(4):
            # Face z has masses 0, 2/4 on its pair, and 1/4 on the others.
            hit = sum(first)-first[z]+first[z ^ 1]
            total += (4*isolated(first, z) + hit*isolated(yes, z)
                      + (4-hit)*isolated(no, z))
        best = max(best, total)
    return F(best, 4*4*2)
