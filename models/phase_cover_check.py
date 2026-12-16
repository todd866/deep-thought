"""Independent exact partition and direct collision replay at every leaf vertex."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

if __package__:
    from .phase_cover import FACES, SHIFTS, RADIUS, collision
else:
    from phase_cover import FACES, SHIFTS, RADIUS, collision


def det(x,y,z):
    a,b,c = x
    d,e,f = y
    g,h,i = z
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def val(row, pt):
    a,b,c,d = row
    x,y,z,w = pt
    return a*x+b*y+c*z-d*w


def vertices(rows):
    pts = set()
    for triple in combinations(rows,3):
        a,b,c,d = zip(*triple)
        w = det(a,b,c)
        if not w:
            continue
        p = (det(d,b,c),det(a,d,c),det(a,b,d),w)
        if w<0:
            p = tuple(-i for i in p)
        if all(val(row,p)<=0 for row in rows):
            pts.add(p)
    if not pts:
        raise ArithmeticError("a strict cut lost its interior")
    return pts


@lru_cache(None)
def verify_vertex(point,i,shift):
    pulses = (F(0),)*6+tuple(x/3 for x in point)+(F(0),)
    # Keep the same real lift throughout this closed cell, including x=1.
    adjusted = tuple(s-int(x) for x,s in zip(point,shift))
    record, histories = collision(pulses,i,adjusted)
    # Verify the unwrapped equations as well. These interpolate linearly.
    kernels = ((1,2,0,1,-2,-3,2,-2,1), (1,2,3,1,-2,-3,-4,1,1),
               (1,3,3,1,-4,-1,-2,-1))
    noise = [x-y for x,y in zip(histories[0][2],histories[1][2])]
    for j in range(2+(i==2)):
        pos = j+int(i==1)
        expected = (1 if i==2 else -1)*(point[pos]-shift[pos])
        if sum(a*b for a,b in zip(kernels[i],noise[j:])) != expected:
            raise ArithmeticError("incorrect real lift")
    if histories[0][0] == histories[1][0]:
        raise ArithmeticError("same rule twice")
    for rule,x,errors in histories:
        if max(map(abs,errors)) > RADIUS/2:
            raise ArithmeticError("out of budget")
        for pulse,err,reading in zip(pulses,errors,record,strict=True):
            a,b,c,d = x
            x = b,c,d,(a+b+rule[2]*c+rule[3]*d+pulse)%1
            if (x[-1]+err)%1 != reading:
                raise ArithmeticError("records disagree")


def partition():
    cube = ((1,0,0,1),(-1,0,0,0),(0,1,0,1),(0,-1,0,0),(0,0,1,1),(0,0,-1,0))
    pending = [(cube,vertices(cube))]
    leaves = 0
    for i in (1,0,2):
        for shift in SHIFTS[i]:
            j,k,l = shift
            walls = [(99*a,99*b,99*c,4*h+99*(a*j+b*k+c*l)) for a,b,c,h in FACES[i]]
            next_cells = []
            for region,pts in pending:
                if any(all(val(row,v)>=0 for v in pts) for row in walls):
                    next_cells.append((region,pts))
                    continue
                for row in walls:
                    values = [val(row,v) for v in pts]
                    if max(values)<=0:
                        continue
                    if min(values)>=0:
                        next_cells.append((region,pts))
                        break
                    other = region+(tuple(-a for a in row),)
                    next_cells.append((other,vertices(other)))
                    region = region+(row,)
                    pts = vertices(region)
                else:
                    for x,y,z,w in pts:
                        verify_vertex((F(x,w),F(y,w),F(z,w)),i,shift)
                    leaves += 1
            pending = next_cells
    if pending:
        raise ArithmeticError("uncovered cells")
    return leaves


if __name__ == "__main__":
    print(partition(),verify_vertex.cache_info())
