"""Private one-round magic square under bounded phase-density changes."""
from fractions import Fraction as F
from itertools import combinations, permutations, product

PAIRS = tuple(combinations(range(3),2))
CHANNELS = tuple(permutations((F(0),F(1,2),F(1))))
CYCLIC = tuple(CHANNELS[0][j:]+CHANNELS[0][:j] for j in range(3))
BINARY = (CHANNELS[0],CHANNELS[0][::-1])


def target(p,bit):
    """A message impossible on the sacrificed row."""
    return p.index(1-bit)


def equilibrium(channels):
    return len({sum(col) for col in zip(*channels,strict=True)})==1


def contrast(channels,weights):
    return max(abs(sum(w*(p[i]-p[j]) for p,w in zip(channels,weights,strict=True)))
               for i,j in PAIRS)


def extreme_vectors(n):
    """Vertices of [-1,1]^n intersected with the zero-sum hyperplane."""
    for v in product((-1,0,1),repeat=n):
        if not sum(v) and v.count(0)<=1:
            yield v


def risk(channels,epsilon=F(1,2)):
    """Exact supremum for equal-length sectors. The vertices are limits."""
    n = len(channels)
    if not 0<=epsilon<1 or not equilibrium(channels):
        raise ValueError("require nominal privacy and distortion in [0,1)")
    return max(contrast(channels,tuple((1+epsilon*g)/n for g in v))
               for v in extreme_vectors(n))


def certificate(channels):
    """Bound from the three squared row contrasts for a uniform partition."""
    return max(sum((p[i]-p[j])**2 for p in channels)/len(channels) for i,j in PAIRS)


def transport_lift(g,epsilon):
    """Piecewise-linear inverse map at sector boundaries, centered displacement."""
    if not g or sum(g) or max(map(abs,g))>1 or not 0<=epsilon<1:
        raise ValueError("invalid density")
    primitive = [F(0)]
    for u in g:
        primitive.append(primitive[-1]+F(u)*epsilon/len(g))
    offset = (max(primitive)+min(primitive))/2
    return tuple(F(i,len(g))+v-offset for i,v in enumerate(primitive))
