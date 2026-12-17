"""One deliberately chosen payoff-gradient law on ordered line phases."""
from fractions import Fraction
from math import fsum,isfinite,pi,sin,sqrt


def check(values):
    if len(values)<2 or not all(isfinite(x) for x in values):
        raise ValueError("need at least two finite coordinates")


def gaps(x):
    return [b-a for a,b in zip(x,x[1:])]+[pi+x[0]-x[-1]]


def lock_order(omega):
    check(omega)
    omega = tuple(map(Fraction,omega))
    order = sorted(range(len(omega)), key=omega.__getitem__, reverse=True)
    if any(8*len(omega)*(omega[i]-omega[j])>=1 for i,j in zip(order,order[1:])):
        return None
    return order


def sources(omega):
    check(omega)
    n = len(omega)
    omega = tuple(map(Fraction,omega))
    return [Fraction(1,8*n)+omega[(i+1)%n]-w for i,w in enumerate(omega)]


def force(d):
    # Continue with the endpoint slopes beyond the fixed-order chamber.
    if d<0:
        return 1/16-d/32
    if d>pi:
        return -1/16-(d-pi)/32
    return -sqrt(2)/16*sin((d-pi/2)/2)


def kick(x,omega):
    check(x)
    check(omega)
    if len(x)!=len(omega):
        raise ValueError("one frequency per rank")
    n = len(x)
    total = [0.]*n
    mean = fsum(omega)/n
    for i in range(n):
        for j in range(i):
            f = force(x[i]-x[j])
            total[i] += f
            total[j] -= f
    return [16*(w-mean+z/n) for w,z in zip(omega,total)]


def step(x,omega):
    return [a+b for a,b in zip(x,kick(x,omega))]


def reverse(y,omega,tol=1e-12):
    """Invert the continued map. Stop on the contraction residual bound."""
    if not 0<tol<1:
        raise ValueError("invalid tolerance")
    x = list(y)
    for _ in range(200):
        nxt = [a-b for a,b in zip(y,kick(x,omega))]
        if max(abs(a-b) for a,b in zip(nxt,x))*sqrt(len(y)) <= tol/3:
            return nxt
        x = nxt
    raise ArithmeticError("inverse iteration did not meet tolerance")


def doubled(state,omega):
    x,z = state
    return step(x,omega),reverse(z,omega)
