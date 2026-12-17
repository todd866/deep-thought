"""Paired lossless sections tuned to a band of possible addresses."""
from fractions import Fraction as F
from math import comb, cos, isqrt, pi, sqrt


def design(n,m,width,spread):
    """m even, with poles at midpoints of a symmetric interval."""
    if m%2 or m<2 or n<1:
        raise ValueError("positive even order and positive deadline required")
    r = 1-spread/sqrt(n)
    if not 0<r<1:
        raise ValueError("invalid radius")
    return [(-r*r,2*r*cos(width*(2*j+1)/m/sqrt(n))/(1+r*r)) for j in range(m//2)]


def residuals(inputs,sections):
    state = [(0,0)]*len(sections)
    for u in inputs:
        for j,(a,c) in enumerate(sections):
            s,y = state[j]
            t = (1-a*a)*u+a*s
            state[j] = y-c*t,c*y+(1-c*c)*t
            u = s-a*u
        yield u


def estimate(n,sections):
    v = [0.]*(n+1)
    k = n//2
    v[k] = 1.
    for j in range(k,0,-1):
        v[j-1] = v[j]*j/(n-j+1)
    for j in range(k,n):
        v[j+1] = v[j]*(n-j)/(j+1)
    out = list(residuals(v,sections))
    return sqrt(max(0,1-sum(x*x for x in out[:-1])/sum(x*x for x in v)))


def certify(n,params,d=2**24):
    """Exact lower bound on squared relative bias at q=1/2 for rounded gates."""
    pairs = [(round(a*d),round(c*d)) for a,c in params]
    if not all(abs(a)<d and abs(c)<d for a,c in pairs):
        raise ValueError("singular scaling")
    states = [(0,0)]*len(pairs)
    w,loss = 1,0
    for j in range(n):
        u = w
        for i,(a,c) in enumerate(pairs):
            s,y = states[i]
            t = (d*d-a*a)*u+d*a*s
            states[i] = y-c*t//d**3, (c*y*d**3+(d*d-c*c)*t)//d**4
            u = s-a*u//d
        loss += u*u
        w = w*(n-j)//(j+1)
    norm = isqrt(loss)+1+3*d*len(pairs)*n
    return max(F(0),1-F(norm**2,comb(2*n,n)))


if __name__ == "__main__":
    for n,m,width,spread in [(256,16,5.2,.4),(1024,32,5.6,.28),(4096,64,5.8,.16)]:
        bound = certify(n,design(n,m,width,spread))
        print(n,m//2+1,isqrt(10**12*bound.numerator//bound.denominator),
              "millionths of ideal bias")
