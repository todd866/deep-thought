"""Exact budgets for balanced sampling with a shared hidden noise regime."""
from fractions import Fraction as F
from math import ceil


def moments(law):
    """Law entries are (weight, conditional sign bias)."""
    if sum(w for w,z in law)!=1 or any(w<0 or not 0<=z<=1 for w,z in law):
        raise ValueError("expected a probability law on [0,1]")
    b = sum(w*z for w,z in law)
    c = sum(w*z*z for w,z in law)
    return (1-b)/2,(c-b*b)/(1-b*b) if b<1 else None


def examples():
    return ([(F(2,3),F(0)),(F(1,3),F(3,50))],
            [(F(8,9),F(1,100)),(F(1,9),F(1,10))])


def guarantee(q, corr):
    q,corr = F(q),F(corr)
    if not F(1,3)<q<F(1,2) or not 0<=corr<=1:
        raise ValueError("require 1/3 < flip < 1/2, correlation ceiling in [0,1]")
    b = 1-2*q
    c = b*b+(1-b*b)*corr
    if c >= 3*b*b:
        return None
    return ceil((1-c)/(3*b*b-c))


def odd_error(n,q):
    if n<1 or n%2!=1:
        raise ValueError("odd positive panel required")
    q = F(q)
    a,d = q.numerator,q.denominator
    if a==0:
        return F(0)
    # Sum the high tail backwards with exact integer coefficients.
    term = total = a**n
    for k in range(n,n//2+1,-1):
        term = term*k*(d-a)//((n-k+1)*a)
        total += term
    return F(total,d**n)


def mixture_error(n,law):
    return sum(w*odd_error(n,(1-z)/2) for w,z in law)


def first_panel(law):
    moments(law)
    if sum(w for w,z in law if z==0)>=F(2,3):
        if all(z in (0,1) for w,z in law) and sum(w*z for w,z in law)==F(1,3):
            return 1
        return None
    lo,hi = -1,0
    while mixture_error(2*hi+1,law)>F(1,3):
        lo,hi = hi,2*hi+1
    while hi-lo>1:
        mid = (lo+hi)//2
        if mixture_error(2*mid+1,law)<=F(1,3):
            hi = mid
        else:
            lo = mid
    return 2*hi+1


if __name__ == "__main__":
    for law in examples():
        print(moments(law),first_panel(law),float(mixture_error(2001,law)))
    q = F(49,100)
    for r in (0,F(1,2500),F(1,1250),F(2,2499)):
        print(r,guarantee(q,r))
