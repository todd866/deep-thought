"""Optimal finite-horizon reference selection for a fully known initial state."""
from fractions import Fraction as F
from itertools import product

if __package__:
    from .phase_choice import state, step
    from .phase_grid import distance, parameters, tracking_pulse
else:
    from phase_choice import state, step
    from phase_grid import distance, parameters, tracking_pulse


def profiles(start, n, deadline):
    """Simultaneously attainable minimum errors at individual insertions."""
    x = state(start)
    k = len(x)
    parameters(k, n)
    if type(deadline) is not int or deadline < k:
        raise ValueError("require at least one complete register")
    stream = []
    for _ in range(deadline):
        x = step(x)
        stream.append(x[-1])
    alphabet = [F(i, k-1) for i in range(k-1)]
    for seed in product(alphabet, repeat=k):
        y = seed
        errors = []
        for incoming in stream:
            y = step(y)
            errors.append(distance([n*(incoming-y[-1])])/n)
        yield tuple(errors), seed


def scores(start, n, deadline):
    """Minimum uniform error on ticks k..deadline for each initial reference."""
    for errors, seed in profiles(start, n, deadline):
        yield max(errors), seed


def best_plan(start, n, deadline):
    x = state(start)
    score, seed = min(scores(x, n, deadline))
    y = seed
    commands = []
    for _ in range(deadline):
        p = tracking_pulse(x, y, n)
        commands.append(p)
        x, y = step(x, p), step(y)
    return score, seed, tuple(commands)


def extend(word, length):
    """Free ternary trajectory, starting with four symbols."""
    a = list(word)
    while len(a) < length:
        a.append(sum(a[-4:]) % 3)
    return a


def minimum_survivors(length):
    """Normalize the four initial forbidden symbols to zero by translation."""
    if type(length) is not int or length < 4:
        raise ValueError("expected length >= 4")
    choices = [extend(seed, length)[4:] for seed in product((1, 2), repeat=4)]
    return min(sum(all(a != b for a, b in zip(f, word)) for word in choices)
               for f in product(range(3), repeat=length-4))


if __name__ == "__main__":
    witness = state(F(i, 64) for i in (3, 1, 7, 56))
    for t in range(4, 10):
        costs = [v for v, _ in scores(witness, 8, t)]
        print(t, minimum_survivors(t), sum(v <= F(1, 24) for v in costs), min(costs))
