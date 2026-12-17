"""Exact comparison of Pauli shifts and an equal-weight delay under local mixing."""
from fractions import Fraction as F
from math import comb

from models.square_spectrum import certify
from models.square_tuning import tapered, sqrt_lower


def tree(count):
    """Breadth-first ternary tree, one internal vertex per qubit."""
    leaves = [""]
    for i in range(count):
        base = leaves.pop(0)
        leaves.extend(base + c for c in "XYZ")
    return leaves


def strings(count):
    """Paths anticommute at the first split. Pad shallower leaves to equal weight."""
    sites = {}
    leaves = tree(count)
    out = []
    for leaf in leaves:
        ops = {sites.setdefault(leaf[:i],len(sites)): c for i,c in enumerate(leaf)}
        if len(leaf)<len(leaves[-1]):
            ops[count] = "Z"
        out.append(ops)
    return out


def min_prefix(j):
    """Minimum total length for j ternary prefix words (a lower bound on axis weight)."""
    depth,power = 0,1
    while 3*power <= j:
        power *= 3
        depth += 1
    return max(j,depth*j+(3*(j-power)+1)//2)


def shift_bound(n,cut,d):
    """Upper bound squared, q=1/2. Local retention 1-1/d."""
    term,tail = 1,0
    for k in range(cut-1):
        tail += term*term
        term = term*(n-k)//(k+1)
    mass = F(tail,comb(2*n,n))
    return mass+(1-mass)*F(d-1,d)**(2*min_prefix(cut))


def delay_bound(nominal,n,weight,d):
    """Lower bound with the nominal reader by the contraction inequality."""
    mean_square = (F(n,2)+1)**2+F(n*n,4*(2*n-1))
    return nominal-F(weight,d)*(sqrt_lower(mean_square)+F(1,10**12))


if __name__ == "__main__":
    nominal = sqrt_lower(certify(4096,tapered()))
    print("delay >=",float(delay_bound(nominal,4096,4,10**6)))
    for cut in (1800,1900,1950,1960,1970):
        bound = shift_bound(4096,cut,10**6)
        print(cut,min_prefix(cut),"shift <=",float(sqrt_lower(bound)+F(1,10**12)))
