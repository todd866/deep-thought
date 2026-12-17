"""Local reconstruction from labeled expected payoffs near the uniform lock."""
from math import acos, fsum, pi, sqrt
from models.square_harmonics import pair


def stable_tree(n):
    """A two-hub tree with circular edge lengths at most n/3."""
    if n < 3:
        raise ValueError("need at least three lines")
    h = n//2
    edges = {(0,h)} if h == 1 else {(0,h//2),(h//2,h)}
    for i in range(1,n):
        if i in (h,h//2):
            continue
        hub = 0 if min(i,n-i) <= abs(i-h) else h
        edges.add(tuple(sorted((i,hub))))
    return sorted(edges)


def measure(x, edges):
    n = len(x)
    return {(i,j): pair((j-i)*pi/n+x[j]-x[i]) for i,j in edges}


def recover(n, readings):
    """Invert a spanning tree of exact, consistent readings on the local branch."""
    if n < 3:
        raise ValueError("need at least three lines")
    graph = [[] for _ in range(n)]
    for (i,j),score in readings.items():
        if not 0 <= i < j < n:
            raise ValueError("expected ordered labels")
        k = 2*(j-i)-n
        if not k:
            continue
        c = (score-.5)*4*sqrt(2)-1
        if not sqrt(.5)-1e-14 <= c <= 1+1e-14:
            raise ValueError("invalid payoff")
        delta = pi/2 + (2 if k>0 else -2)*acos(min(1.,c)) - (j-i)*pi/n
        graph[i].append((j,delta))
        graph[j].append((i,-delta))
    values = [None]*n
    values[0] = 0.
    queue = [0]
    for i in queue:
        for j,delta in graph[i]:
            if values[j] is None:
                values[j] = values[i]+delta
                queue.append(j)
    if len(queue)!=n:
        raise ValueError("non-diametric graph is disconnected")
    mean = fsum(values)/n
    return tuple(a-mean for a in values)


def quarter_tree(n):
    """Fixed-label readout, allowing crossings between unmeasured lines."""
    if n < 16:
        raise ValueError("quarter-tree bound requires at least 16 lines")
    hubs = [(k*n+2)//4 for k in range(4)]
    edges = list(zip(hubs,hubs[1:]))
    for i in range(n):
        if i in hubs:
            continue
        nearest = (8*i+n)//(2*n)
        j = hubs[(nearest+1)%4]
        edges.append(tuple(sorted((i,j))))
    return edges


def radius_tree(n, *, optimal=False):
    """Uniform stability by default, or largest closed radius for this n."""
    if n < 3:
        raise ValueError("need at least three lines")
    if optimal:
        m, rem = divmod(n,4)
        if rem in (1,3) or n == 4:
            step = m + (rem == 3)
            return [tuple(sorted((i*step%n,(i+1)*step%n))) for i in range(n-1)]
        low = m-1 if rem == 0 else m
        width = 1
    elif n <= 8:
        return [(i,i+1) for i in range(n-1)]
    else:
        low = (n+7)//8
        width = n//3-low

    # From each block start reach the next width vertices via one shared hub.
    seen = {0}
    edges = []
    def attach(i,j):
        if j not in seen:
            edges.append(tuple(sorted((i,j))))
            seen.add(j)
    for start in range(0,n-1,width):
        hub = (start-low)%n
        attach(start,hub)
        for j in range(start+1,min(start+width+1,n)):
            attach(hub,j)
    return edges
