"""Minimal-width private phase reader. Leaves are paths of child indices."""
from collections import deque
from math import cos, pi, prod


def tree(d):
    if type(d) is not int or d < 1:
        raise ValueError("positive integer channel count required")
    frontier = deque([()])
    nodes = []
    for _ in range(d):
        v = frontier.popleft()
        nodes.append(v)
        frontier.extend(v+(i,) for i in range(3))
    return tuple(nodes), tuple(frontier)


def rate(height, node):
    return 1/(3**(height-len(node))-1)


def initial(height, leaf):
    return prod((1+(4 if i == 0 else -2)*rate(height,leaf[:k]))/3
                for k,i in enumerate(leaf))


def feature(v, leaf):
    if leaf[:len(v)] != v:
        return 0j
    return (1+0j, complex(-.5,3**.5/2), complex(-.5,-3**.5/2))[leaf[len(v)]]


def row(height, leaves, leaf, v, angle):
    """A distribution over next leaves, not a persistent probability vector."""
    k = len(v)
    if leaf[:k] != v:
        return [float(x == leaf) for x in leaves]
    r = rate(height,v)
    keep = (1-2*r)/3
    i = leaf[k]
    result = []
    for x in leaves:
        if x[:k] != v:
            result.append(0.)
            continue
        j = x[k]
        c = cos(angle + 2*pi*(i-j)/3)
        residual = 2*r*(1+c)/3 if j == i else (1+2*r*c)/3
        result.append((keep if x == leaf else 0.) + residual/3**(len(x)-k-1))
    return result


def first_row(height, leaves, v, angle):
    """One draw from the blank state, with initialisation integrated out."""
    weights = [initial(height,x) for x in leaves]
    rows = [row(height,leaves,x,v,angle) for x in leaves]
    return [sum(p*q for p,q in zip(weights,col)) for col in zip(*rows)]


def write_row(height, leaves, leaf, v, angle):
    """First round only. Visit ancestors before descendants."""
    k = len(v)
    if leaf[:k] != v:
        return [float(x == leaf) for x in leaves]
    r = rate(height,v)
    return [(1+2*r*cos(angle-2*pi*x[k]/3))/3**(len(x)-k)
            if x[:k] == v else 0. for x in leaves]


def block_row(state, angles):
    """Comparison model only. All d inputs arrive simultaneously."""
    d = len(angles)
    if not d or not 0 <= state <= 2*d:
        raise ValueError("invalid block or state")
    n = 2*d+1
    return [sum(1+cos(a+2*pi*j*(state-s)/n)
                for j,a in enumerate(angles,1))/(d*n) for s in range(n)]
