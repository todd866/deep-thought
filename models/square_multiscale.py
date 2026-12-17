"""Exact comparison of three address layouts under local mixing."""
from fractions import Fraction as F
from math import comb

from models.square_rotate import certified_bias
from models.square_tuning import tapered,sqrt_lower
from models.square_spectrum import certify
from models.square_exposure import delay_bound


def projection(n,width,blocks):
    """Total energy of the first disjoint block averages over all partial signals."""
    if width*blocks > n+1 or min(width,blocks) < 1:
        raise ValueError("blocks must fit in the address register")
    prefix = [0]
    term = 1
    for k in range(n+1):
        prefix.append(prefix[-1]+term)
        term = term*(n-k)//(k+1)
    numerator = sum(min(blocks,1+j//width)*(prefix[min(n+1,j+width)]-prefix[j])**2
                    for j in range(n+1))
    return F(numerator,width*comb(2*n,n))


def profile():
    a,b,c = [projection(4096,width,2112//width) for width in (96,48,24)]
    return {3:a,5:b-a,6:c-b,11:2049-c}


def multiscale(retention):
    a = sum(energy*(1-retention**h)/(1+retention**h)
            for h,energy in profile().items())
    return (1-a)/(1+a)


def ceiling_squared(n,h,epsilon):
    """Any invariant signal span with all weights at least h, q=1/2."""
    mean = h*(n+2)
    variance = F((2*h*n)**2,4*(2*n-1))
    return 1-mean*epsilon+F(mean*(mean-1)+variance,2)*epsilon**2


def bounds():
    eps = F(1,10**6)
    large = certified_bias(4096,22,5,1-eps)
    compact = delay_bound(sqrt_lower(certify(4096,tapered())),4096,4,10**6)
    for h,lower in ((5,large),(4,compact),(3,multiscale(1-eps))):
        yield lower,sqrt_lower(ceiling_squared(4096,h,eps))+F(1,10**12)


if __name__ == "__main__":
    print({k:float(v) for k,v in profile().items()})
    for lo,hi in bounds():
        print(int(lo*10**6), -(-hi*10**6//1), "millionths of optimal bias")
