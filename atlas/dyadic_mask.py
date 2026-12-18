"""A cyclic clock deciding when to sample, independently of source values."""
from math import isqrt


def width(m):
    return 1 << (max(1,isqrt(m//6)).bit_length()-1)


def mask(states):
    if states < 1:
        raise ValueError("positive scheduler budget required")
    if states < 3:
        return 1,{0}
    h = 3 << ((states//3).bit_length()-1)
    active = {h//3,2*(h//3)}
    q = 1
    while q < h//3:
        m = h//q
        k = width(m)
        active.update(q*(2+12*i)%h for i in range(k))
        # All residues attained by 12*k*j+c modulo m = 3 times a power of two.
        stride = min(12*k,m)
        for c in (5,11):
            active.update(q*z for z in range(c%stride,m,stride))
        q *= 2
    return h,active


def witness(h,p):
    if p <= 0 or p%3 or (h != 1 and (h < 3 or h%3 or (h//3) & (h//3-1))):
        raise ValueError("supported clock and positive multiple of three required")
    q = p & -p
    k = width(h//q)
    x = q*(2+12*((-(p//q//12))%k))
    return x,x+p


def readings(S,H):
    h,active = mask(H)
    cycles,tail = divmod(5*S//3,h)
    return cycles*len(active)+sum(0<r<=tail for r in active)


def lower(S,H):
    """Uniform bound over all cycle lengths h <= H <= S."""
    if not 1 <= H <= S or S < 3:
        raise ValueError("expected 1 <= H <= S and S >= 3")
    T = 5*S//3
    d = S//3-5*S//27
    # floor(T/h) >= T/(2h), T/h+1 <= 2T/h
    return min((S+5)//6,isqrt((T*d-1)//(8*H))+1)
