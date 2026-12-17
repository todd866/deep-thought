"""Exact arithmetic for a single Bell-pair row with fixed unit directions."""
from fractions import Fraction as F
from itertools import combinations

from models.square_backward import corners


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def triangle(sides):
    """Squared minimum enclosing radius from three squared lengths."""
    x,y,z = sorted(sides)
    if z >= x+y:
        return z/4
    return x*y*z/(4*x*y-(x+y-z)**2)


def frame(a,b,c):
    """Input G23, G31, G12. Return det G, R3², R4² and squared face clearance."""
    a,b,c = map(F,(a,b,c))
    det = 1+2*a*b*c-a*a-b*b-c*c
    if det < 0 or max(abs(a),abs(b),abs(c)) > 1:
        raise ValueError("invalid Gram matrix")
    gram = ((1,c,b),(c,1,a),(b,a,1))
    adj = ((1-a*a,a*b-c,a*c-b),(a*b-c,1-b*b,b*c-a),(a*c-b,b*c-a,1-c*c))
    def mul(m,x):
        return tuple(dot(row,x) for row in m)
    words = corners(1)
    edges = {}
    for i,j in combinations(range(4),2):
        v = tuple(x-y for x,y in zip(words[i],words[j]))
        edges[i,j] = dot(v,mul(gram,v))
    three = max(triangle(edges[e] for e in combinations(face,2))
                for face in combinations(range(4),3))
    u = mul(adj,(a,b,c))
    masses = [det+dot(s,u) for s in words]
    if not det or min(masses) <= 0:
        return det,three,three,F(0)
    four = 3+dot(u,(a,b,c))/det
    clearance = min(m*m/(det*dot(s,mul(adj,s))) for m,s in zip(masses,words))
    return det,three,four,clearance


def volume_squared_bound(full_lower, restricted_upper):
    """Lower bound on det G from certified correlation bounds (not raw trials)."""
    low,high = map(F,(full_lower,restricted_upper))
    if not 0 <= low <= 2 or not 0 <= high <= 3 or high*high < F(8,3):
        raise ValueError("inconsistent row bounds")
    delta = max(F(0),low**2-high**2)
    if delta > F(1,3):
        raise ValueError("squared gap exceeds the geometric ceiling")
    return (3*delta)**3


def binary_control_upper_squared(lower):
    """Upper bound R3² using six lower bounds on two-word correlations.

    Keys are pairs of indices into corners(1). The complement edge probes
    the opposite sign of the same inner product. No optimality assumed.
    """
    pairs = set(combinations(range(4),2))
    if set(lower) != pairs:
        raise ValueError("need six labeled binary controls")
    bounds = {e:F(x) for e,x in lower.items()}
    if any(x<0 or x>2 for x in bounds.values()):
        raise ValueError("binary control outside [0,2]")
    edges = {}
    for e in pairs:
        other = tuple(sorted(set(range(4))-set(e)))
        edges[e] = 16-4*bounds[other]**2
        if edges[e] < 4*bounds[e]**2:
            raise ValueError("opposite binary bounds incompatible")
    # For arbitrary upper lengths a triangle need not exist. The uniform
    # worst-edge bound always holds via the three-weight variance identity.
    return min(F(4),max(edges.values())/3)


def binary_determinant_bound(lower):
    """Direct Gram bound from the same six controls. Compare with the gap bound."""
    binary_control_upper_squared(lower)
    m = 1-min(map(F,lower.values()))**2/2
    return max(F(0),1-3*m*m-2*m**3)
