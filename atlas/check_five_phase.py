"""Independent rational checks on the assembled map, including wrapped seams."""
from fractions import Fraction as Q
from itertools import product, combinations

centers = [(10*i,20*i%50) for i in range(5)]
def diff(x,y):
    return tuple((a-b+25)%50-25 for a,b in zip(x,y))
def dist(x,y):
    return max(map(abs,diff(x,y)))
def move(x,back=False):
    for c in centers:
        t = dist(x,c)
        if 0 < t < 10:
            s = min(9*t,(t+80)*Q(1,9)) if back else max(t*Q(1,9),9*t-80)
            return tuple((a+u*s/t)%50 for a,u in zip(c,diff(x,c)))
    return x

assert all(dist(x,y)==20 for x,y in combinations(centers,2))
points = set(product(range(50), repeat=2))
for c in centers:
    for a,b in product((-1,0,1), repeat=2):
        for t in (Q(899,100),Q(901,100),Q(999,100),Q(1001,100)):
            points.add(((c[0]+a*t)%50,(c[1]+b*t)%50))
edges = 0
for x in points:
    y = move(x)
    assert move(y,True)==x and move(move(x,True))==x
    for c in centers:
        if dist(x,c)<=9:
            assert dist(y,c)<=1
    for a,b in ((1,0),(0,1),(1,1),(1,-1)):
        z = ((x[0]+a)%50,(x[1]+b)%50)
        assert Q(1,18)<=dist(y,move(z))<=18
        edges+=1
print(len(points),'round trips in both directions,',edges,'neighbour checks')
