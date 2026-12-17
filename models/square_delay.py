"""Lossless real delay sections for the hidden-clock quantum memory."""
from math import comb, isqrt
from fractions import Fraction as F


def cascade(inputs, a, stages):
    """Stored variables are scaled by sqrt(1-a²) to permit rational tests."""
    states = [0]*stages
    residuals = []
    for u in inputs:
        for i,old in enumerate(states):
            states[i],u = a*old+(1-a*a)*u, old-a*u
        residuals.append(u)
    return states,residuals


def bias_squared(w,a,stages):
    cells,out = cascade(reversed(w),a,stages)
    return sum(x*x for x in cells)/(1-a*a)+out[-1]**2


def certified_fraction(n,stages,p,d):
    """Lower bound for squared relative bias at activity 1/2. No floating point."""
    if not (0 <= p < d and stages >= 1 and n >= 1):
        raise ValueError("invalid reflection or size")
    states = [0]*stages
    loss = 0
    w = 1
    for j in range(n+1):
        u = w
        for i,old in enumerate(states):
            states[i] = (p*d*old+(d*d-p*p)*u)//(d*d)
            u = (d*old-p*u)//d
        if j < n:
            loss += u*u
        w = w*(n-j)//(j+1)
    norm = isqrt(loss)+1+(d+1)*stages*(n+1)
    return max(F(0),1-F(norm*norm,comb(2*n,n)))


if __name__ == "__main__":
    for n,m,p,d in [(256,32,3,4),(1024,64,7,8),(4096,128,15,16)]:
        ratio = certified_fraction(n,m,p,d)
        print(n, (m+2)//2, isqrt(10**12*ratio.numerator//ratio.denominator),
              "millionths of optimal bias")
