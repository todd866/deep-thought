"""Exact linear dimensions from finite word probabilities of a parity-coded Markov chain."""
from fractions import Fraction as F


def machine(m,p):
    if m < 2 or not 0 <= p <= 1:
        raise ValueError("invalid block length or persistence")
    p = F(p)
    states = [(i,x,a) for i in range(m) for x in range(2) for a in range(2 if i else 1)]
    index = {s:k for k,s in enumerate(states)}
    start = [F(1,4*m if i else 2*m) for i,x,a in states]
    edges = [[],[]]
    for s,(i,x,a) in enumerate(states):
        for z in range(2):
            if i < m-1:
                t,w = (i+1,x,a^z), F(1,2)
            else:
                t,w = (0,a^z,0), p if x == a^z else 1-p
            edges[z].append((s,index[t],w))
    return start, edges


def extend(v, edges, reverse=False):
    out = [F(0)]*len(v)
    for i,j,w in edges:
        if reverse:
            i,j = j,i
        out[j] += v[i]*w
    return out


def dimensions(m,p,reverse=False):
    """Prefix rows or suffix columns. Stop when the span is closed."""
    start,edges = machine(m,p)
    frontier = [[F(1)]*len(start) if reverse else start]
    basis = {}
    sizes = []
    while frontier:
        new = []
        for v in frontier:
            for j,u in basis.items():
                if v[j]:
                    v = [a-v[j]*b for a,b in zip(v,u)]
            pivot = next((i for i,x in enumerate(v) if x),None)
            if pivot is None:
                continue
            basis[pivot] = [a/v[pivot] for a in v]
            new.extend(extend(v,e,reverse) for e in edges)
        sizes.append(len(basis))
        if len(basis)==len(start):
            break
        frontier = new
    return sizes
