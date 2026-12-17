"""Binary recording policies that read only the earlier recorded pilot bits."""
from fractions import Fraction as F

if __package__:
    from .square_precision_floor import BINARY, MIDDLE
else:
    from square_precision_floor import BINARY, MIDDLE


def design(left, right):
    """Probabilities of L+, L-, R+, R- tests, then sum and difference tests."""
    l, r = F(left), F(right)
    x, y = max(abs(l), abs(r)), min(abs(l), abs(r))
    if x > 1:
        raise ValueError("estimated overlap out of bounds")
    weights = [F(0)]*6
    i = int(l >= 0)
    j = 2 + int(r >= 0)
    if y*(1+3*x) > 1-x:
        weights[i] = (3+abs(l))/(2*(1+abs(l)))
        weights[j] = (3+abs(r))/(2*(1+abs(r)))
    else:
        weights[i if abs(l) >= abs(r) else j] = (x*x-y*y)*(3+x)/(2*(1+x))
        weights[4] = (4-(l+r)**2)/4
        weights[5] = (4-(l-r)**2)/4
    total = sum(weights)
    return tuple(w/total for w in weights)


def schedule(n, plus, minus, remaining):
    """n trials per pilot test. plus and minus count ones for the two tests."""
    if not (isinstance(n, int) and n > 0 and isinstance(remaining, int) and remaining > 0
            and all(isinstance(k, int) and 0 <= k <= n for k in (plus, minus))):
        raise ValueError("invalid pilot counts or remaining trial count")

    def clip(num):
        return min(F(1), max(F(-1), F(num, n)))

    weights = design(clip(2*(plus-minus)), clip(2*(plus+minus-n)))
    counts = [int(remaining*w) for w in weights]
    order = sorted(range(6), key=lambda k: remaining*weights[k]-counts[k], reverse=True)
    for i in order[:remaining-sum(counts)]:
        counts[i] += 1
    return tuple(zip(BINARY+MIDDLE, counts, strict=True))
