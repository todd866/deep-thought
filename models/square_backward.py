"""Reverse feedback with at most two reports per Bob question."""
from itertools import product
from math import sqrt


def optimum(c):
    if not 0 <= c <= 1:
        raise ValueError("full sign moment must lie in [0,1]")
    return max(((7+sqrt(1+c*c))/9,4), ((12+3*sqrt(3)*c)/18,6))


def corners(parity):
    return [(a,b,parity*a*b) for a,b in product((-1,1),repeat=2)]


def targets(vectors, parity):
    return [tuple(sum(a*b for a,b in zip(s,col)) for col in zip(*vectors))
            for s in corners(parity)]


def variance(points, probs):
    cols = list(zip(*points))
    return sum(sum(p*x*x for p,x in zip(probs,col)) -
               sum(p*x for p,x in zip(probs,col))**2 for col in cols)


def six_upper(types, c):
    """Types are None for Z and transverse pairs for curve generators.
    Diagonal signs are chosen separately. The closing edge is frustrated.
    """
    from math import hypot
    points = []
    for generator in types:
        if generator is None:
            points.append((1,0,0))
        else:
            x,y = generator
            points.append(((1-x*x-y*y)/2,c*x,c*y))
    def score(signs):
        vs = [(s*z,x,y) for s,(z,x,y) in zip(signs,points)]
        return sum(hypot(*(a+b for a,b in zip(v,w)))
                   for v,w in zip(vs,vs[1:]+[tuple(-x for x in vs[0])]))
    return max(map(score,product((-1,1),repeat=3)))


if __name__ == '__main__':
    print('crossover',12*sqrt(3)/23)
    for c in (0,.5,.9,.95,1):
        print(c,optimum(c))
