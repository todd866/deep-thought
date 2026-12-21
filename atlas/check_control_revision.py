"""Realise prescribed early guesses in strictly periodic, noiseless worlds."""
from math import isqrt
from check_control_learning import estimate


def verify(script, truth):
    # Repeat one finite word from tick zero. The true influence is constant.
    period = (len(script)**2+2)**2
    def background(t):
        r = t % period
        block = isqrt(r)
        n = isqrt(block)
        if n and block == n*n+1 and n <= len(script):
            return truth ^ script[n-1]
        return 0

    for n, expected in enumerate(script, 1):
        data = []
        for j in range(n**4, (n*n+2)**2):
            assert background(j) == background(j+period)
            data.append(background(j) ^ (truth & (isqrt(j) % 2)))
        assert estimate(n, 0, data) == expected
    return period


if __name__ == "__main__":
    for code in range(256):
        for truth in (0, 1):
            verify([(code >> j) & 1 for j in range(8)], truth)
    p = verify([1-(j//10)%2 for j in range(100)], 0)
    print("512 scripts/worlds passed. Ten alternating ten-stage runs, constant zero influence, period", p)
