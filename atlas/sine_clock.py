"""Wrapped simulation with independent bounded perturbations and passive readout."""
from math import sin, tau, prod
from random import Random

def check(primes, steps):
    rng = Random(42)
    hits = set(range(steps))
    for p in primes:
        x = -0.5
        powers = []
        a = 1
        while 3*a <= p:
            powers.append(a)
            a *= 3
        words = [tuple((a*r % p)/p for a in powers) for r in range(p)]
        for t in range(steps):
            home = min(x % (tau*p), (-x) % (tau*p)) < tau/2
            assert home == (t % p == 0)
            if not home:
                hits.discard(t)
            reading = [(a*x/(tau*p) + rng.choice((-0.02, 0.02))) % 1 for a in powers]
            matches = [r for r, word in enumerate(words)
                       if all(abs((u-v+0.5) % 1-0.5) < 0.05 for u,v in zip(reading, word))]
            assert matches == [t % p]
            x = (x + tau - sin(x)/2 + rng.choice((-0.125, 0.125))) % (tau*p)
    hits = sorted(hits)
    assert hits == list(range(0, steps, prod(primes)))
    print(len(primes)*steps, "local readings checked, joint hits", hits)

if __name__ == "__main__":
    check([11, 13, 17], 5000)
    check([11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1000)
