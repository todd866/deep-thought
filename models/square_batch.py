"""Batched fixed-configuration score queries. Each oracle call receives a tuple
of sorted edges and returns a mapping from those edges to noisy expectations.
"""
from itertools import combinations
from math import asin, isfinite, pi, sqrt
from models.square_endpoint import predict
from models.square_gram_readout import _clip, dot, from_scores, payoff
from models.square_harmonics import pair


def batched(n,oracle,epsilon,rounds=2,*,block_width=None):
    if n<3 or not isfinite(epsilon) or epsilon<=0 or rounds not in (1,2,3):
        raise ValueError("need n>=3, positive finite error and 1 to 3 rounds")
    if block_width is not None and (rounds!=2 or type(block_width) is not int
                                    or not 1<=block_width<=n):
        raise ValueError("block_width requires two rounds and an integer from 1 to n")
    if epsilon>=1/1600:
        return lambda i,j: pair(0.)
    cache = {}
    def key(i,j):
        return (i,j) if i<j else (j,i)
    def issue(edges):
        todo = tuple(sorted({key(i,j) for i,j in edges if i!=j}-cache.keys()))
        if todo:
            answers = oracle(todo)
            for edge in todo:
                cache[edge] = _clip(answers[edge],pair(0.),pair(pi/2))
    def read(i,j):
        return pair(0.) if i==j else cache[key(i,j)]
    if rounds==1:
        issue(combinations(range(n),2))
        return read

    width = block_width or max(1,round(n**(1/3)))
    first = [(0,i) for i in range(1,n)]
    if rounds==2:
        for k in range(0,n,width):
            first.extend(combinations(range(k,min(n,k+width)),2))
    issue(first)
    c = [1.] + [dot(read(0,i)) for i in range(1,n)]
    p = min(range(1,n),key=lambda i:abs(c[i]))
    second = [(p,i) for i in range(n)]
    if abs(c[p])<=.95:
        issue(second)
        return predict(n,read,epsilon)

    groups = [[i for i in range(n) if s*c[i]>0] for s in (1,-1)]
    def distance(i,j):
        f = min(pair(pi/6),read(i,j))
        return asin(_clip((8*(f-.5)-sqrt(2))**2-1,0.,.5))
    if rounds==3:
        for group in groups:
            second.extend((group[0],i) for i in group)
        issue(second)
        third = []
        for group in groups:
            if group:
                a = max(group,key=lambda i:distance(group[0],i))
                third.extend((a,i) for i in group)
        issue(third)
        return predict(n,read,epsilon)

    landmarks = {}
    for group in groups:
        blocks = {}
        for i in group:
            blocks.setdefault(i//width,[]).append(i)
        anchors = set()
        for block in blocks.values():
            ends = max(combinations(block,2),key=lambda e:distance(*e),
                       default=(block[0],block[0]))
            anchors.update(ends)
            for i in block:
                landmarks[i] = ends
        second.extend(combinations(sorted(anchors),2))
    issue(second)
    _,entry = from_scores(n,read,epsilon)

    def estimate(i,j):
        if i==j:
            return pair(0.)
        if c[i]*c[j]<0:
            return payoff(entry(i,j))
        i,j = key(i,j)
        def to_anchor(a):
            return max(distance(b,a)-distance(b,j) for b in landmarks[j])
        d = max(to_anchor(a)-distance(a,i) for a in landmarks[i])
        return pair(_clip(d,0.,pi/6))
    return estimate
