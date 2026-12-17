"""Generate a finite common phase list with a specified failure bound."""
from fractions import Fraction as F
from math import isqrt
from secrets import randbits


def plan(m, confidence=20):
    """Return angle bits, list length, r and absolute threshold tolerance."""
    if type(m) is not int or m < 2 or type(confidence) is not int or confidence < 1:
        raise ValueError("need integer m >= 2 and positive confidence bits")
    d = 2*m-1
    q = 0
    while (d.bit_length()-1)*4**q < 28*d:
        q += 1
    r = F(1, 2**q)
    delta = r/(1024*4**m)
    if F(1,3*4**(2*m)) > delta:
        raise ValueError("omitted tail exceeds the measurement budget")
    inverse = max(48, 4*(isqrt(d-1)+1))
    count = inverse*(d*(6+q)+confidence)
    return d+2, count, r, delta


def phases(m, confidence=20, draw=randbits):
    """Stream exact phase commands in turns, including two calibration phases."""
    bits, count, _, _ = plan(m,confidence)
    n = 1 << bits
    yield F(1,4)
    yield F(3,8)
    for _ in range(count):
        j = draw(bits)
        if type(j) is not int or not 0 <= j < n:
            raise ValueError("invalid random word")
        yield F(j+(n if 2*j < n else 0), 4*n)


def _sine_table():
    """Integer approximations scaled by 4096, uniform error below 1/256."""
    from math import factorial
    table = []
    for j in range(1024):
        x = F(314159,100000)*(2*j+1-2048*(j >= 512))/1024
        y = sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(9))
        table.append(round(4096*y))
    return table


def certify(m, commands):
    """Return a lower bound on squared norming strength for this list."""
    d = 2*m-1
    table = _sine_table()
    gram = [[0]*d for _ in range(d)]
    n = 0
    for t in commands:
        if type(t) is not F or not F(1,8) <= t < F(3,8):
            raise ValueError("need exact carrier-safe turns")
        row = [table[((t.numerator << (j+12))//t.denominator)%1024] for j in range(d)]
        for i,x in enumerate(row):
            for j in range(i+1):
                gram[i][j] += x*row[j]
        n += 1
    if not n:
        raise ValueError("empty list")
    margin = min(gram[i][i]-sum(abs(gram[max(i,j)][min(i,j)])
                 for j in range(d) if j != i) for i in range(d))
    return max(F(0), F(margin,n*4096**2*d)-F(513,65536))
