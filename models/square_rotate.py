"""Exposure certificate for block-rotated exact Clifford addresses."""
from fractions import Fraction as F
from math import comb


def profile(qubits,short,depth):
    """Expand every leaf at depth 'depth' except 'short', then breadth first."""
    count = 3**depth-short
    remaining = qubits-(3**depth-1)//2
    if short<0 or count<=0 or remaining<count:
        raise ValueError("unavailable depths")
    heights = {depth:short}
    while remaining:
        expand = min(remaining,count)
        if count>expand:
            heights[depth] += count-expand
        remaining -= expand
        count = 3*expand
        depth += 1
        heights[depth] = 0
    heights[depth] = count
    return {h:v for h,v in heights.items() if v}


def certified_bias(n,block,short_depth,retention):
    """Fraction of optimal bias, fair activity and the nominal decoder."""
    if n<1 or block<1 or not 0<retention<=1:
        raise ValueError("invalid deadline, block length or local retention")
    short = (n+block)//block
    depths = profile((n+2)//2,short,short_depth)
    total = F(n+2,2)
    tail = min(total,F(block**2,8))
    def cost(h):
        return (1-retention**h)/(1+retention**h)
    a = (total-tail)*cost(short_depth)+tail*cost(max(depths))
    return (1-a)/(1+a)


def gradient(n):
    w = [comb(n,k) for k in range(n+1)]+[0]
    return F(sum((k+1)*(b-a)**2 for k,(a,b) in enumerate(zip(w,w[1:]))),
             comb(2*n,n))


if __name__ == "__main__":
    print(profile(2049,187,5))
    print(float(certified_bias(4096,22,5,F(999999,10**6))))
