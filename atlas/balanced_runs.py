"""Local random half turns with independent shuffles of named bits."""
from fractions import Fraction as F
from math import factorial, log2
from atlas.record_winding import CYCLE


def classes(k):
    if k < 1:
        raise ValueError("positive bank size required")
    return 2*factorial(k)**3*F(3,2)**(k-1)


def independent_entropy(k):
    return 3*log2(factorial(k))+(k+1)/2


def trace(signs, orders):
    u = 0
    for layer,sign in enumerate(signs):
        for _ in range(3):
            nxt = (u+sign)%6
            bank = (CYCLE[u]^CYCLE[nxt]).bit_length()-1
            yield bank, orders[bank][layer]
            u = nxt


def weight(signs,turn=F(1,3)):
    p = F(1,2)/factorial(len(signs))**3
    for a,b in zip(signs,signs[1:]):
        p *= turn if a!=b else 1-turn
    return p


if __name__ == "__main__":
    from atlas.run_classes import counts
    for k in [1,2,3,5,10,20]:
        print(k, int(classes(k)), *(round(h,5) for h in
              (independent_entropy(k),log2(classes(k)),log2(sum(counts(k).values())))))
