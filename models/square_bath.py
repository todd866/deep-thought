"""Norm-preserving nonlinear scatterer. Vectors are deviations from the lock."""
from math import cos,fsum,hypot,pi,sin,sqrt


def scale(t,x):
    return tuple(t*v for v in x)


def add(x,y):
    return tuple(a+b for a,b in zip(x,y,strict=True))


def force_change(t,delta):
    """Stable difference of the linearly continued force across a step."""
    if delta<0:
        return -force_change(pi-t,-delta)
    before = min(delta,max(0.,-t))
    inside = min(delta-before,max(0.,pi-max(0.,t)))
    mid = max(0.,t)+inside/2
    return -(delta-inside)/32-sqrt(2)/8*cos((mid-pi/2)/2)*sin(inside/4)


def activation(lock):
    """Centered phase map. Frequency terms cancel in T(lock+x)-T(lock)."""
    n = len(lock)
    def response(x):
        if n!=len(x) or n<2:
            raise ValueError("one coordinate per rank required")
        total = [0.]*n
        for i in range(n):
            for j in range(i):
                change = force_change(lock[i]-lock[j],x[i]-x[j])
                total[i] += change
                total[j] -= change
        mean = fsum(x)/n
        return tuple(t-mean+16*z/n for t,z in zip(x,total))
    return response


def chart(x,y,response,inverse=False):
    nx,ny = hypot(*x),hypot(*y)
    if not ny:
        return x,y
    radius = hypot(nx,ny)
    v = scale(1/ny,y)
    a = scale(1/radius,response(scale(radius,v)))
    if hypot(*a)>.5000000001:
        raise ValueError("response must contract toward zero by at least half")
    z = scale(1/radius,x)
    if inverse:
        delta = add(z,scale(-1,a))
        b = fsum(t*u for t,u in zip(delta,a))
        k = 1-hypot(*a)**2
        r = (b+hypot(b,sqrt(k)*hypot(*delta)))/k
        u = add(delta,scale(r,a))
    else:
        u = add(z,scale((ny/radius)**2/(1+nx/radius),a))
    # Compute the residual squared norm without subtracting nearly equal radii.
    if inverse:
        # 1-|input|²=(1-|u|)(1+|u|-2u.a-(1-|u|)|a|²)
        den = 1+r-2*fsum(t*q for t,q in zip(u,a))-(1-r)*hypot(*a)**2
        out_y = ny*sqrt((1+r)/den)
    else:
        r = nx/radius
        den = 1+r-2*fsum(t*q for t,q in zip(z,a))-(1-r)*hypot(*a)**2
        out_y = ny*sqrt(den/(1+r))
    return scale(radius,u),scale(out_y,v)


def gate(x,y,response):
    first,second = chart(x,y,response,True)
    return chart(second,first,response)


def tick(state,response):
    x,ring = state
    if not ring:
        raise ValueError("a ring needs at least one cell")
    visible,emitted = gate(x,ring[0],response)
    return visible,ring[1:]+(emitted,)


def reflect(state):
    return state[0],state[1][::-1]
