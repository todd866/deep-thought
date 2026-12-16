"""Causal pad extraction from two rigid rotors and fixed semicircle readers."""
from fractions import Fraction as F

ORDER = (0,3,4,5,1,2,6,7)


def sensor(phase,t):
    """Half-open semicircle at sample t starting at zero."""
    return int((F(phase)-F(3*t,16))%1 >= F(1,2))


def record(phase,count):
    return tuple(sensor(phase,t) for t in range(count))


def label(cell):
    value = 8*(cell//8)+ORDER.index(cell%8)
    return tuple((value>>i)&1 for i in range(3,-1,-1))


def table(count,depth):
    out = {}
    for cell in range(16):
        word = record(F(cell,16),count)
        code = label(cell)[:depth]
        if word in out and out[word]!=code:
            raise ValueError("not determined by these samples")
        out[word] = code
    return out


RELEASE = (1,4,5,8)
READERS = tuple(table(n,j+1) for j,n in enumerate(RELEASE))


def pad(tick,left,right):
    """One warm-up sample, then one per tick up to eight samples total."""
    if not 1<=tick<=8:
        raise ValueError("eight game ticks")
    stage = (tick-1)//2
    n = RELEASE[stage]
    available = min(tick+1,8)
    if len(left)!=available or len(right)!=available:
        raise ValueError("require the exact available prefixes")
    return READERS[stage][(left if tick%2 else right)[:n]][stage]


def stream(x,y):
    return tuple(pad(t,record(x,min(t+1,8)),record(y,min(t+1,8))) for t in range(1,9))
