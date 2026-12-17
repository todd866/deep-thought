"""Numerical end-to-end experiment at m=12. Inputs are fractions of a turn."""
from fractions import Fraction as F
from itertools import zip_longest
from math import fsum, sin, tau
from random import Random

from .observer_binary import observe, query_counts
from .observer_random_phase import plan, phases


def features(t, size):
    # Reduce dyadic turns before calling sine, including high frequencies.
    q = float(t)
    carrier = sin(tau*q)
    return 2*carrier, tuple(carrier*sin(tau*((q*2**j)%1)) for j in range(size))


def dot(x, y):
    return fsum(a*b for a,b in zip(x,y))


def project(rows, start, delta, max_passes=200):
    """Accept only after a full sweep with no violated constraints."""
    x = list(start)
    updates = 0
    for sweep in range(1,max_passes+1):
        error = 0.
        changed = False
        for row,target in rows:
            r = dot(row,x)-target
            error = max(error,abs(r))
            if abs(r) > 4*delta:
                scale = (r-(3*delta if r > 0 else -3*delta))/dot(row,row)
                x = [v-scale*w for v,w in zip(x,row)]
                updates += 1
                changed = True
        if not changed:
            return tuple(x),sweep,updates,error
    raise ArithmeticError("no verified sweep before numerical pass limit")


def decode(ask, seed=42):
    m = 12
    coarse = m-((m.bit_length()+1)//2)-1
    _,count,_,drift = plan(m)
    delta = float(drift)
    radius = 4.**(-coarse)
    bits = (F(radius)/drift).numerator.bit_length()-1
    assert radius/2**bits == delta
    def initial(i,h):
        return ask(F(1,4)+(F(1,2**(i+2)) if i else 0),float(h))
    _,prefix = observe(coarse,initial)
    x = tuple(map(float,prefix))+(0.,)*(2*m-coarse)
    rows = []
    for t in phases(m,draw=Random(seed).getrandbits):
        base,row = features(t,len(x))
        estimate,width = base+dot(row,x),radius
        for _ in range(bits):
            yes = ask(t,estimate)
            if type(yes) is not bool:
                raise TypeError("need a Boolean comparison")
            width *= 0.5
            estimate += width if yes else -width
        rows.append((row,estimate-base))
    result,sweeps,updates,residual = project(rows,x,delta)
    return result, dict(queries=sum(query_counts(coarse))+(count+2)*bits,
                        sweeps=sweeps,updates=updates,residual_units=residual/delta)


def experiment(coeff, adversary):
    calls = 0
    previous = None
    delta = float(plan(12)[3])
    def ask(t,h):
        nonlocal calls, previous, value
        if previous != t:
            # Independent signed phase reduction for the test signal.
            def sine(j):
                residue = (t.numerator << j) % t.denominator
                if 2*residue > t.denominator:
                    residue -= t.denominator
                return sin(tau*(residue/t.denominator))
            value = sine(0)*(2+fsum(c*sine(j) for j,c in enumerate(coeff)))
            previous = t
        shift = adversary(calls,t,h,value)
        if abs(shift) > 1:
            raise ValueError("shift out of budget")
        calls += 1
        return value >= h+shift*delta
    value = None
    recovered,stats = decode(ask)
    assert calls == stats["queries"]
    stats["error_units"] = fsum(abs(a-b) for a,b in zip_longest(coeff,recovered,fillvalue=0.))/4.**(-12)
    return stats
