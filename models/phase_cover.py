"""Three-dimensional exact cover test for ten fixed commands."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd

if __package__:
    from .phase_windows import PAIRS, sensor_weights
else:
    from phase_windows import PAIRS, sensor_weights


def cross(a,b):
    x,y,z = a
    p,q,r = b
    return y*r-z*q,z*p-x*r,x*q-y*p


def primitive(v):
    g = gcd(*v)
    return tuple(x//g for x in v)


def columns(i):
    rule, weights, _, _ = PAIRS[i]
    w = tuple(sensor_weights(rule, weights))
    m = 2+(i==2)
    return list(zip(*[(0,)*j+w+(0,)*(m-1-j) for j in range(m)]))


@lru_cache(None)
def facets(i, size=10):
    cols = columns(i)[:size]
    m = len(cols[0])
    if m == 2:
        normals = [(a,-b) for b,a in cols]
    else:
        normals = [cross(a,b) for a,b in combinations(cols,2)]
    result = set()
    for n in normals:
        if not any(n):
            continue
        u = primitive(n)
        h = sum(abs(sum(a*b for a,b in zip(u,c))) for c in cols)
        row = (0,)*int(i==1)+u+(0,)*int(i==0)
        result.add((*row,h))
        result.add((*(-x for x in row),h))
    return sorted(result)


FACES = tuple(facets(i) for i in range(3))
SHIFTS = (list(product((0,1),(0,1),(0,))),
          list(product((0,),(0,1),(0,1))),
          list(product((0,1), repeat=3)))


def margin(point):
    """Twice the critical reading error, capped by the nearest lift search."""
    x,y,z = (F(a)%1 for a in point)
    return min(max(abs(a*(x-j)+b*(y-k)+c*(z-l))/h for a,b,c,h in faces)
               for faces, shifts in zip(FACES, SHIFTS) for j,k,l in shifts)


def cube():
    return {(*v,1):frozenset(enumerate(v)) for v in product((0,1),repeat=3)}


def value(row, v):
    a,b,c,d = row
    x,y,z,w = v
    return a*x+b*y+c*z-d*w


def split(poly, row):
    vals = {v:value(row,v) for v in poly}
    low = {v:f for v,f in poly.items() if vals[v]<0}
    high = {v:f for v,f in poly.items() if vals[v]>0}
    if not high:
        return poly, {}
    if not low:
        return {}, poly
    common = {v:f|{row} for v,f in poly.items() if vals[v]==0}
    for v,f in low.items():
        for w,g in high.items():
            if len(f&g)>=2:
                p = primitive(tuple(vals[w]*a-vals[v]*b for a,b in zip(v,w)))
                common[p] = (f&g)|{row}
    return low|common, high|common


def subtract(poly, rows):
    cuts = []
    for row in rows:
        vs = [value(row,v) for v in poly]
        if min(vs)>=0:
            yield poly
            return
        if max(vs)>0:
            cuts.append((max(vs),row))
    for _, row in sorted(cuts, reverse=True):
        poly, other = split(poly,row)
        if other:
            yield other
        if not poly:
            break


def uncovered(r):
    u,v = r.numerator,r.denominator
    cells = [cube()]
    for i in (1,0,2):
        for j,k,l in SHIFTS[i]:
            rows = [(a*v,b*v,c*v,h*u+(a*j+b*k+c*l)*v) for a,b,c,h in FACES[i]]
            cells = [p for cell in cells for p in subtract(cell,rows)]
            if not cells:
                return []
    return [tuple(sum(F(v[i],v[3]) for v in cell)/len(cell) for i in range(3))
            for cell in cells]

OPTIMAL = (F(56,99), F(167,198), F(122,297))
RADIUS = F(4,99)


def lift_errors(i, target, r):
    """Invert the projected box by peeling columns off the right."""
    cols = columns(i)
    remaining = list(target)
    out = [F(0)]*10
    m = len(cols[0])
    for j in range(9,m-1,-1):
        lo,hi = -r,r
        for row in facets(i,j):
            normal = row[1:3] if i == 1 else row[:m]
            coeff = sum(a*b for a,b in zip(normal,cols[j]))
            rhs = sum(a*b for a,b in zip(normal,remaining))-r*row[3]
            if coeff > 0:
                lo = max(lo,rhs/coeff)
            elif coeff < 0:
                hi = min(hi,rhs/coeff)
            elif rhs > 0:
                raise ValueError("outside projected box")
        if lo > hi:
            raise ValueError("empty interval")
        out[j] = (lo+hi)/2
        remaining = [a-b*out[j] for a,b in zip(remaining,cols[j])]
    for j in reversed(range(m)):
        out[j] = remaining[j]
        remaining = [a-b*out[j] for a,b in zip(remaining,cols[j])]
    if any(remaining) or max(map(abs,out))>r:
        raise ValueError("invalid lift")
    return tuple(out)


def collision(pulses, pair, shift, r=RADIUS):
    """Reconstruct both physical histories from a feasible lift."""
    if __package__:
        from .phase_noise import dot, residuals
    else:
        from phase_noise import dot, residuals
    point = tuple((3*F(p))%1 for p in pulses[6:9])
    t = tuple(a-b for a,b in zip(point,shift))
    goal = (tuple(-x for x in t[:2]), tuple(-x for x in t[1:]), t)[pair]
    errors = lift_errors(pair,goal,r)
    l,_,h,_ = PAIRS[pair]
    le = tuple(a/2 for a in errors)
    he = tuple(-a for a in le)
    zeros = [0]*10
    u,v = residuals(l,le,zeros), residuals(h,he,zeros)
    y = [F(0)]*10
    start = 3 if pair==1 else 2
    if pair==2:
        for j in range(3):
            y[3+j] = (y[2+j]+(v[j]-u[j])/3)%1
    else:
        y[start:start+4] = [((v[j]-u[j])/3)%1 for j in range(4)]
    for j in reversed(range(start)):
        y[j] = (y[j+4]-dot(l[1:],y[j+1:j+4])-pulses[j+4]-u[j])/l[0]%1
    for j in range(start+4,10):
        y[j] = (dot(l,y[j-4:j])+pulses[j]+u[j-4])%1
    def history(rule,noise):
        x = tuple((a-b)%1 for a,b in zip(y[:4],noise[:4]))
        for j in range(3,-1,-1):
            x = ((x[-1]-pulses[j]-dot(rule[1:],x[:3]))%1,)+x[:3]
        return rule,x,noise
    return tuple(y), (history(l,le),history(h,he))

def schedule():
    return (F(0),)*6+tuple(p/3 for p in OPTIMAL)+(F(0),)


def decode(readings, eta, pulses=None):
    """Necessary feasibility test for each rule when each projection is below half a turn."""
    if __package__:
        from .phase_noise import centered, dot, residuals
    else:
        from phase_noise import centered, dot, residuals
    pulses = schedule() if pulses is None else pulses
    if len(readings)!=10 or len(pulses)!=10 or not 0 <= eta < F(1,36):
        raise ValueError("expected ten ticks and reading error in [0,1/36)")
    keep = {a for left,_,right,_ in PAIRS for a in (left,right)}
    for i,(left,u,right,v) in enumerate(PAIRS):
        for rule,w in ((left,u),(right,v)):
            r = residuals(rule,readings,pulses)
            projected = [centered(dot(w,r[j:j+len(w)])) for j in range(2+(i==2))]
            x,y,z = ((projected+[0]) if i==0 else ([0]+projected) if i==1 else projected)
            if any(a*x+b*y+c*z > h*eta for a,b,c,h in FACES[i]):
                keep.discard(rule)
    return keep
