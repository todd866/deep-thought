"""Hidden cells of the nonlinear scatterer from consecutive visible readings.

The response must fix zero and be globally 1/2-Lipschitz (SQUARE_DECODE.md).
"""
from math import hypot,sqrt,ulp

from models.square_bath import chart,gate,scale

RATE = 1/sqrt(2)  # Lipschitz bound for displacement


def _sub(x,y):
    return tuple(a-b for a,b in zip(x,y,strict=True))


def _norm(x,y):
    return hypot(hypot(*x),hypot(*y))


def _part(other,own,radius,vector,response):
    """(1-own/radius)*response(radius*vector/other), where other=|vector|."""
    weight = (other/radius)**2/(1+own/radius)
    if not weight:
        return (0.,)*len(vector)
    return scale(weight,response(tuple(radius*(v/other) for v in vector)))


def displacement(a,b,response):
    """D(a,b): the pair (a,b) before the chart shows (x,z)=(a,b)+D(a,b)."""
    na,nb = hypot(*a),hypot(*b)
    radius = hypot(na,nb)
    if not radius:
        return (0.,)*len(a),(0.,)*len(b)
    return _part(nb,na,radius,b,response),_part(na,nb,radius,a,response)


def prechart(x,z,response,limit=400):
    """Fixed point (a,b) of (a,b)=(x,z)-D(a,b)."""
    if len(x)!=len(z):
        raise ValueError("readings need equal length")
    a,b = tuple(x),tuple(z)
    tolerance = 8*ulp(_norm(x,z))
    for _ in range(limit):
        da,db = displacement(a,b,response)
        new = _sub(x,da),_sub(z,db)
        step = _norm(_sub(new[0],a),_sub(new[1],b))
        a,b = new
        # Exact steps shrink by RATE, so one that does not is rounding.
        if step<=tolerance:
            return a,b
    raise ValueError("fixed point did not settle")


def decode(x,z,response):
    """Incoming y and outgoing w with gate(x,y,response)=(z,w) up to rounding."""
    a,b = prechart(x,z,response)
    seen,y = chart(a,b,response)
    after,w = chart(b,a,response)
    if not _norm(_sub(seen,x),_sub(after,z))<=1e-9*_norm(x,z):
        raise ValueError("readings not reproduced: is the response 1/2-Lipschitz?")
    return y,w


def decode_trace(visible,response):
    """(y_t,w_t) for each consecutive pair of visible readings."""
    return tuple(decode(x,z,response) for x,z in zip(visible,visible[1:]))


def stitch(visible,origin,response):
    """State (x,incoming,outgoing) at index origin of a visible window.

    Later ticks consume incoming in order; outgoing holds earlier emissions,
    newest first. Cells outside the window are not determined by it.
    """
    if not 0<=origin<len(visible):
        raise ValueError("origin must index the window")
    hidden = decode_trace(visible,response)
    incoming = tuple(y for y,_ in hidden[origin:])
    outgoing = tuple(w for _,w in hidden[:origin])[::-1]
    return tuple(visible[origin]),incoming,outgoing


def advance(state,response):
    """One tick on the line; an exhausted incoming queue is quiet."""
    x,incoming,outgoing = state
    y = incoming[0] if incoming else (0.,)*len(x)
    z,w = gate(x,y,response)
    return z,incoming[1:],(w,)+outgoing


def reverse(state):
    """Exchange the queues; advancing then runs time backwards."""
    return state[0],state[2],state[1]
