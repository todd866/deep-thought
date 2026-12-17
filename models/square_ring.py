"""Weighted cue rings and sensitivity of oscillator log-product calibration."""
from math import asin, cos, fsum, hypot, isfinite, pi, sin, sqrt


def normalized(weights):
    w = tuple(weights)
    if len(w)<3 or any(not isfinite(x) or x<=0 for x in w):
        raise ValueError("need at least three positive finite weights")
    s = fsum(w)
    return tuple(x/s for x in w)


def angles(weights):
    w = normalized(weights)
    if len(w)%2 == 0:
        return (0.,)*len(w)
    # Scale the multiplier by the smallest weight for highly unequal rings.
    small = min(w)
    ratios = [small/x for x in w]
    lo,hi = 0.,sqrt(.5)
    for _ in range(65):
        t = (lo+hi)/2
        if fsum(asin(t*r) for r in ratios) < pi/4:
            lo = t
        else:
            hi = t
    return tuple(2*asin(hi*r) for r in ratios)


def deficit(weights):
    w = normalized(weights)
    return sqrt(2)/4*fsum(x*sin(d/4)**2 for x,d in zip(w,angles(w)))


def sensitivity_squared(weights):
    w = normalized(weights)
    return fsum(1/x for x in w)/4 if len(w)%2 else float('inf')


def calibrate(log_products):
    b = tuple(log_products)
    if len(b)<3 or len(b)%2 == 0:
        raise ValueError("odd ring required for unique calibration")
    return tuple(fsum((-1)**j*b[(i+j)%len(b)] for j in range(len(b)))/2
                 for i in range(len(b)))


def strategy(weights):
    """Each row gives the center, previous leaf and next leaf angles."""
    d = angles(weights)
    step = [pi/2-x for x in d]
    centers = [0.]
    for x in step[:-1]:
        centers.append(centers[-1]+x)
    # The axis lines close modulo pi. Flip both leaves on a closing edge
    # whose transported center is the negative of the initial center.
    flip = round(fsum(step)/pi)%2*pi
    return tuple((u, u-pi/2+d[i-1]/2+(flip if i==0 else 0),
                  u+pi/2-d[i]/2+(flip if i==len(d)-1 else 0))
                 for i,u in enumerate(centers))


def direct_score(weights):
    """Contract the two averaged axes with optimal Bell-pair responses."""
    w = normalized(weights)
    frames = strategy(w)
    def avg(a,b):
        return ((cos(a)+cos(b))/2,(sin(a)+sin(b))/2)
    score = 0.
    for i,(u,_,v) in enumerate(frames):
        z,y,_ = frames[(i+1)%len(w)]
        a,b = avg(u,y),avg(v,z)
        score += w[i]*(.5+(hypot(a[0]+b[0],a[1]+b[1])+hypot(a[0]-b[0],a[1]-b[1]))/8)
    return score
