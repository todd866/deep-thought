"""Integer lower certificates for dimension at positive relative tolerance."""
from fractions import Fraction
from math import ceil,comb,isqrt


def certificate(n,tau):
    """Return a proven lower bound, with optional (B,N,k,required rank) witness."""
    t = Fraction(tau)
    if n<3 or not 0<t<=Fraction(1,16):
        raise ValueError("need n>=3, 0<tau<=1/16")
    lower = max(2,ceil(min(Fraction(n,16),1/(5400*t))))
    # For n>=3 the cone in dimension one has only coincident lines.
    result = lower,None
    B = isqrt(t.denominator//(10000*t.numerator))
    N = n-4*B-1
    if B<4 or N<1:
        return result
    k,M = 0,1
    while M<N:
        k += 1
        M *= B*B
        required = ceil(Fraction(N*M,M+N-1))
        lo,hi = 1,required
        while lo<hi:
            mid = (lo+hi)//2
            if comb(mid+k-1,k)>=required:
                hi = mid
            else:
                lo = mid+1
        if lo>result[0]:
            result = lo,(B,N,k,required)
    return result
