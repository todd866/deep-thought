"""Integer enclosures for saturated initial value +3 and constant adverse inputs."""
from fractions import Fraction as Q

S = 10**24

def step(x, m):
    t = Q(x, S)
    return S * (t + (3*t-t**3)/24 - Q(m, 12000))

def trace(m, limit):
    low = high = 3*S
    for n in range(1, limit+1):
        # f' = (9 - x²)/8 is nonnegative throughout the clipping interval.
        assert 0 < low <= high <= 3*S
        low = max(-3*S, step(low, m)//1)
        high = min(3*S, -((-step(high, m))//1))
        assert low <= high
        if high <= 0:
            return n
        assert low > 0, 'enclosure too wide to certify sign'
    return None

assert trace(1000, 10000) is None
assert trace(1001, 1000) == 961
print('1000 channels positive through 10000 holds. 1001 first fail on hold 961.')
