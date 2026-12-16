"""One local feedback comparison chooses the seventh reference angle."""
from fractions import Fraction as F

if __package__:
    from .square_rotors import RELEASE,READERS,record
else:
    from square_rotors import RELEASE,READERS,record

# Reference offsets in sixteenths of a turn for a rotor moving by -3/16.
OFFSETS = (0,0,-2,-3,-3,-2)
ORDER = (0,3,1,2,4,5,6,7)
DEADLINES = (1,3,5,7)


def reference(history):
    if len(history)<6:
        return OFFSETS[len(history)]
    if len(history)==6:
        return 0 if history[0]!=history[1] else -3
    if len(history)==7:
        return 0
    raise ValueError("eight ticks only")


def sense(phase,count,errors=None):
    if not 0<=count<=8:
        raise ValueError("invalid horizon")
    out = []
    for t in range(count):
        delta = 0 if errors is None else errors[t]
        offset = reference(out)
        out.append(int((phase+delta-F(3*t+offset,16))%1>=F(1,2)))
    return tuple(out)


def read_table(j):
    labels = {}
    for cell in range(16):
        history = sense(F(cell,16),DEADLINES[j])
        value = 8*(cell//8)+ORDER.index(cell%8)
        bit = (value>>(3-j))&1
        if bit!=labels.setdefault(history,bit):
            raise ValueError("bit unavailable at deadline")
    return labels


LEFT = tuple(read_table(j) for j in range(4))


def pad(left,right):
    t = len(left)
    if t!=len(right) or not 1<=t<=8:
        raise ValueError("provide the two prefixes through the current round")
    j = (t-1)//2
    if t%2:
        return LEFT[j][left]
    return READERS[j][right[:RELEASE[j]]][j]


def stream(x,y):
    left,right = sense(x,8),record(y,8)
    return tuple(pad(left[:t],right[:t]) for t in range(1,9))
