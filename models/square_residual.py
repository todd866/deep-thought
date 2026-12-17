"""Two centered simplices sharing an axis. Exact rays, no floating projections."""
from fractions import Fraction
from math import sqrt
from models.square_cone import dot


def simplex_pair(n,rho):
    """Return unnormalized rays in redundant coordinates of span n-1."""
    rho = Fraction(rho)
    if n<3 or not 0<rho<=Fraction(1,8):
        raise ValueError("require n>=3 and 0<rho<=1/8")
    split = n//2
    rows = []
    for i in range(n):
        size = split if i<split else n-split
        mean = Fraction(1,size)
        rows.append((Fraction(1),)+tuple(
            rho*(int(i==j)-mean) if (j<split)==(i<split) else Fraction(0)
            for j in range(n)))
    return rows


def isolate(n,rho,i,j):
    if not 0<=i<j<n:
        raise ValueError("ordered pair required")
    v = simplex_pair(n,rho)
    a = n//2
    if j<a or i>=a:
        v[i] = v[j]
    else:
        rho = Fraction(rho)
        normal = (rho,)+tuple((a*x+(n-a)*y)/rho for x,y in zip(v[i][1:],v[j][1:]))
        coeff = 2*dot(v[i],normal)/dot(normal,normal)
        v[i] = tuple(x-coeff*y for x,y in zip(v[i],normal))
    return v


def score_gap(u,v,x,y):
    """Absolute payoff change, rationalizing to avoid cancellation near a lock."""
    def sine(a,b):
        return sqrt(1-Fraction(dot(a,b)**2,dot(a,a)*dot(b,b)))
    s,t = sine(u,v),sine(x,y)
    return abs(s-t)/(8*(sqrt(1+s)+sqrt(1+t)))
