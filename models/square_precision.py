"""Finite phase packing and causal dyadic reads for private binary play."""
from fractions import Fraction as F


def grid(bits):
    if bits<1:
        raise ValueError("positive bits per phase required")
    return tuple(F(2*i+1,2**(bits+1)) for i in range(2**bits))


def read(x,velocity,errors):
    """Turn the half-circle reader using only time, known drift and past bits."""
    value = 0
    for j,delta in enumerate(errors):
        cut = F(2*value+1,2**(j+1))+j*velocity
        phase = x+j*velocity+delta
        bit = int((phase-cut)%1<F(1,2))
        value = 2*value+bit
        yield bit


def pad(phases,velocities,errors):
    """One new bit per rotor per tick, consumed one at a time."""
    streams = [read(x,v,e) for x,v,e in zip(phases,velocities,errors,strict=True)]
    for block in zip(*streams,strict=True):
        yield from block


def separation(x,y):
    return max(min((a-b)%1,(b-a)%1) for a,b in zip(x,y,strict=True))


def midpoint(x,y):
    return tuple((a+((b-a+F(1,2))%1-F(1,2))/2)%1 for a,b in zip(x,y,strict=True))


def components(points,radius):
    """For atomic starts equality of two closed error balls counts as contact."""
    left = set(points)
    while left:
        group = {left.pop()}
        todo = list(group)
        while todo:
            x = todo.pop()
            add = {y for y in left if separation(x,y)<=2*radius}
            left -= add
            group.update(add)
            todo.extend(add)
        yield group


def contrast(k):
    """Probability of message one on each row in the one-bit pad game."""
    return (1-k,k,F(1,2))


def shifted_law(delta):
    """Uniform phase, move [1/2-delta,1/2) above the cut, leave the rest."""
    if not 0<=delta<F(1,2):
        raise ValueError("shift must be between zero and half a turn")
    p = F(1,2)+delta
    return tuple((1-p)*a+p*b for a,b in zip(contrast(0),contrast(1),strict=True))
