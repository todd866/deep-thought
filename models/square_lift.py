"""Complement-sector contraction for four quarter-turn pairs."""
from cmath import exp
from itertools import product
from math import prod

SIGNS = (-1, 1)


def lifted(first, site, spectator, sectors, readings, angles, c):
    """Unconditional mass including both sector labels. Effects are (trace/2,z,x+iy)."""
    p,z,u = first
    q,w,v = site
    e,_,h = spectator
    a,b = sectors
    g,j,k = angles
    cross = (u*v*exp(1j*(-1)**a*g)).real
    tail = (h*exp(1j*(j+(-1)**b*k))).real
    return p*q*e/32*(1+z*w+c*prod(readings)*(-1)**(a+b)*cross*tail)


def matrix_element(effect, bit, flip):
    mass,z,u = effect
    return mass*((u.conjugate() if bit else u) if flip else 1+(-1)**bit*z)


def direct(first, site, spectator, sectors, readings, angles, c):
    """Contract the unreduced 16-word state with four local effects."""
    value = 0j
    for bits in product(range(2),repeat=4):
        i,j,k,l = bits
        if (i^j,k^l) != sectors:
            continue
        for flip in (False,True):
            amp = (1j**sum(bits))*(-1j)**(4-sum(bits))*c if flip else 1
            amp *= matrix_element(first,i,flip)*matrix_element(spectator,k,flip)
            amp *= matrix_element(site,i,flip)
            for bit,r,angle in zip(bits[1:],readings,angles):
                amp *= matrix_element((.5,0,r*exp(1j*angle)),bit,flip)
            value += amp/16
    if abs(value.imag)>1e-12:
        raise ArithmeticError(value)
    return value.real


def shared_weight(first, site):
    p,z,_ = first
    q,w,_ = site
    return sum(p*(1+s*z)*q*(1+s*w)/2 for s in SIGNS)
