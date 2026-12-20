"""Use exact whole-turn numerators, updating until the proven cutoff."""
from itertools import product
from fractions import Fraction


def survives(d):
    numerator = d
    denominator = 1
    for _ in range(sum(x*x for x in d) + 1):
        numerator = tuple(a+b for a,b in zip(numerator, numerator[1:]+numerator[:1]))
        denominator *= 2
        if any(n % denominator for n in numerator):
            return False
    return True


if __name__ == "__main__":
    count = 0
    for m in range(1, 7):
        for d in product(range(-2, 3), repeat=m):
            predicted = d == d[2:]+d[:2] and (d[0]+d[-1]) % 2 == 0
            assert survives(d) == predicted, d
            count += 1
    assert not survives((1,0,1,0))
    assert not survives((1,0,-1,0))
    assert survives((1,-1,1,-1))
    for k in range(1, 65):
        a = Fraction(1, 2*(k+1))
        gap = min(min(2*j*a, 1-2*j*a) for j in range(1, k+1))
        assert gap == Fraction(1, k+1)
        assert (2*(k+1)*a) % 1 == 0
    print(count, "profiles and 64 probe margins passed")
