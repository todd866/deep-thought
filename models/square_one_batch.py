"""Decode four independent tables collected before inspecting any outcome.
Use a precise reference row plus three complete tables. All inputs are means.
"""
from math import asin, ceil, log, pi, sin, sqrt
from models.square_gram_readout import dot, payoff
from models.square_harmonics import pair

LIMIT = 7*pi/16


def repetitions(n,delta):
    """Sufficient repetitions per reference edge and per edge of each table."""
    if n<3 or not 0<delta<=pi/384:
        raise ValueError("need n>=3 and 0<delta<=pi/384")
    eta = delta/10**8
    return ceil(log(200*n)/(2*eta**2)),ceil(513*log(2)/(2*eta**2))


def _radius(f):
    f = max(pair(0.),min(pair(LIMIT),f))
    return asin(max(0.,min(1.,(8*(f-.5)-sqrt(2))**2-1)))


def _read(table,i,j):
    return pair(0.) if i==j else table[min(i,j),max(i,j)]


def _polarize(radii,signs,eta):
    positions = {i:0. for i in radii}
    oriented = []
    for i in sorted(radii,key=radii.get,reverse=True):
        a = radii[i]
        if a<=10000*eta:
            break
        vote = 0
        for j in oriented:
            x = positions[j]
            obs = _read(signs,i,j)
            vote += 1 if abs(obs-pair(a-x))<=abs(obs-pair(-a-x)) else -1
        positions[i] = a if vote>=0 else -a
        oriented.append(i)
    return positions


def _far_radii(group,table,p):
    k = len(group)
    if k<128:
        return {i:_radius(_read(table,i,p)) for i in group}
    row = {j:_radius(_read(table,p,j)) for j in group}
    def radius(i):
        values = [abs(_radius(_read(table,i,j))-row[j]) for j in group]
        return sorted(values,reverse=True)[(k-1)//32]
    return {i:radius(i) for i in group}


def _weights(coords,indices):
    if not indices:
        return {}
    l,r = min(indices,key=coords.get),max(indices,key=coords.get)
    d = coords[r]-coords[l]
    if d==0:
        return {i:((l,1.),) for i in indices}
    if d>LIMIT:
        raise ValueError("span inconsistent with the good-data event")
    den = sin(2*d)
    return {i:((l,sin(2*(coords[r]-coords[i]))/den),
               (r,sin(2*(coords[i]-coords[l]))/den)) for i in indices}


def decode(n,reference,distances,signs,bridge,eta,rng):
    """rng.choice must sample uniformly and independently of the measurements."""
    ref = {i:_read(reference,0,i) for i in range(n)}
    near = [i for i in ref if ref[i]<=pair(3*pi/8)]
    far = [i for i in ref if ref[i]>=pair(5*pi/16)]
    nr = {i:_radius(ref[i]) for i in near}
    fr = _far_radii(far,distances,rng.choice(far)) if far else {}
    a,b = _polarize(nr,signs,eta),_polarize(fr,signs,eta)
    left = [i for i in a if i not in b]
    right = [i for i in b if i not in a]
    try:
        wa = _weights(a,[i for i in left if a[i]<0])
        wa.update(_weights(a,[i for i in left if a[i]>=0]))
        wb = _weights(b,right)
    except ValueError:
        return lambda i,j:pair(0.)

    def read(i,j):
        if i in a and j in a:
            return pair(a[i]-a[j])
        if i in b and j in b:
            return pair(b[i]-b[j])
        if j in wa:
            i,j = j,i
        return payoff(sum(s*t*dot(_read(bridge,u,v))
                          for u,s in wa[i] for v,t in wb[j]))
    return read
