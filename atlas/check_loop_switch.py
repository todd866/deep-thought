"""Sum original two-layer weights without reducing to relative phases."""
from itertools import product
from fractions import Fraction


def direct(n, q, a, b):
    totals = [0,0]
    words = list(product((0,1), repeat=n))
    gradients = [tuple(x[j-1]^x[j] for j in range(n)) for x in words]
    for g,h in product(gradients, repeat=2):
        for x in words:
            w = 1
            for i in range(n):
                u = 1+q*(x[i]==g[i])
                v = 1+q*(x[i]==h[i])
                if i == 0:
                    split = (b*u*v, a*u*u)
                else:
                    w *= u*(a*u+b*v)
            for j in (0,1):
                totals[j] += w*split[j]
    return totals


def formula(n,q,a,b):
    c,d = (1+q)**2+1, 2*(1+q)
    s,t,v = 2*a*c, b*(c+d), b*(c-d)
    return [2**n*(t*(s+t)**(n-1)+v**n), 2**n*s*(s+t)**(n-1)]


if __name__ == "__main__":
    for n in range(1,6):
        for q,a,b in ((0,1,1),(1,1,1),(8,2,3),(8,1,2)):
            assert direct(n,q,a,b) == formula(n,q,a,b)
    for n in (1,2,3,4,10):
        alt, shared = formula(n,8,2,3)
        print(n, f"{float(Fraction(shared,alt+shared)):.6%}")
