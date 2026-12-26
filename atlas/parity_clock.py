"""Hidden-boundary parity clock. The cut lies before position zero."""
from fractions import Fraction as F
from random import Random
from atlas.record_rank import margin


def probes(m):
    if m < 2:
        raise ValueError("need at least two positions")
    offsets = range(1,m)
    past = [range(-i,0) for i in offsets]+[range(-i-m,-i) for i in offsets]
    future = [range(0,m-i) for i in offsets]+[range(m-i,2*m-i) for i in offsets]
    return past, future


def moment(m, rho, positions):
    """Average sign product over all phases by counting complete blocks."""
    result = F(0)
    for phase in range(m):
        blocks = {(x+phase)//m for x in positions}
        if len(positions) == m*len(blocks):
            result += F(rho)**len(blocks)
    return result/m


def covariance(m, rho, left, right):
    def mean(xs):
        return moment(m,rho,xs)
    return [[(mean((*x,*y))-mean(x)*mean(y))/4 for y in right] for x in left]


def sample(m, size, seed):
    """Random offset, independent uniform even-parity blocks, one byte per bit."""
    rng = Random(seed)
    offset = rng.randrange(m)
    count = (size+offset+m-1)//m
    raw = bytearray(count*m)
    parity = 0
    table = bytes(i%2 for i in range(256))
    for i in range(m-1):
        column = rng.randbytes(count).translate(table)
        raw[i::m] = column
        parity ^= int.from_bytes(column,'little')
    raw[m-1::m] = parity.to_bytes(count,'little')
    return raw[offset:offset+size]


def evaluate(bits,m):
    """Pack trials vertically. XOR within each probe and count paired ones."""
    left,right = probes(m)
    stride = 5*m+1
    n = len(bits)//stride
    if not n or not isinstance(bits,(bytes,bytearray)) or max(bits)>1:
        raise ValueError("expected a byte per binary observation and at least one trial")
    def pack(xs):
        out = 0
        for j in xs:
            out ^= int.from_bytes(bits[2*m+j:n*stride:stride],'little')
        return out
    a,b = list(map(pack,left)),list(map(pack,right))
    cov = [[F(n*(x&y).bit_count()-x.bit_count()*y.bit_count(),n*n) for y in b] for x in a]
    g = margin(cov)
    return g, min(F(1), 4*len(a)/(1+2*n*g*g/256)**256)


if __name__ == "__main__":
    print(*map(float,evaluate(sample(5,26*3000000,731),5)))
