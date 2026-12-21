"""Check every residue of each group, using integer arithmetic."""
from math import gcd, isqrt, lcm, prod


def check(limit):
    primes = [p for p in range(11, limit+1)
              if all(p % i for i in range(2, isqrt(p)+1))]
    periods = [10]
    for p in primes:
        powers = []
        x = 1
        while 3*x <= p:
            powers.append(x)
            num, den = p + 10*x, 10*p
            periods.append(den // gcd(num, den))
            x *= 3
        # At a reference return the remaining displacements are n*x/p.
        for n in range(p):
            close = all(10*min(n*x % p, -n*x % p) < p for x in powers)
            assert close == (n == 0)
    first = 10 * prod(primes)
    assert first == lcm(*periods) and first >= 3**len(periods)
    return len(periods), max(periods), first


if __name__ == "__main__":
    for limit in (23, 47, 97, 997):
        d, local, joint = check(limit)
        print(limit, d, local, joint if limit < 997 else f"{len(str(joint))} digits")
