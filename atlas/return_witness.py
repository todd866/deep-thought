"""Search a finite binary record for paired-return witnesses.

The search is deliberately incomplete. Every reported step can be
checked using integer counts without knowing the generating phases.
"""
from itertools import accumulate


def prefixes(bits):
    if any(b not in (0,1) for b in bits):
        raise ValueError("expected binary entries")
    return list(accumulate(bits,initial=0))


def check(p,k,c,n,i,j):
    """Check two return segments with low and high count, respectively."""
    if not (0 <= k <= n and min(i,j) >= 0 and max(i,j)+n+k < len(p)):
        return False
    return (all(p[t+k]-p[t] == c for t in (i,j,i+n,j+n)) and
            p[j+n]-p[j] == p[i+n]-p[i]+1)


def search(p,k,c,window=80):
    starts = [i for i in range(len(p)-k) if p[i+k]-p[i]==c]
    seen = {}
    for a, i in enumerate(starts):
        for t in starts[a+1:a+1+window]:
            n = t-i
            if n < k:
                continue
            u = p[t]-p[i]
            if (n,u-1) in seen:
                return n,seen[n,u-1],i
            if (n,u+1) in seen:
                return n,i,seen[n,u+1]
            seen[n,u] = i
    return None


def chain(bits,num,den):
    """Greedy chain for a rational reference rate num/den."""
    if den <= 0:
        raise ValueError("positive denominator required")
    p = prefixes(bits)
    k = c = 0
    while True:
        witness = search(p,k,c)
        if witness is None:
            return
        n,i,j = witness
        assert check(p,k,c,n,i,j)
        candidates = [(t,n+k) for t in (i,j)] + [(t+k,n-k) for t in (i,j)]
        def error(pair):
            a,b = pair
            return abs((p[a+b]-p[a])*den-b*num)
        start,size = max(candidates,key=error)
        assert 2*(error((start,size))-abs(c*den-k*num)) >= den
        yield k,c,n,i,j,start,size
        k,c = size,p[start+size]-p[start]


def spread(p,k):
    """Two equal-length counts constrain every possible constant rate."""
    if not 0 < k < len(p):
        raise ValueError("block length outside record")
    counts = [(b-a,i) for i,(a,b) in enumerate(zip(p,p[k:]))]
    return min(counts),max(counts,key=lambda item:item[0])
