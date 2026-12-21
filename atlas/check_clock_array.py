"""Exhaust all binary words of the two promised periods through length 16."""
from itertools import product


def decode(samples):
    q = len(samples)
    # On the even-period candidate, j*p visits -j modulo q.
    block = tuple(samples[-j] for j in range(q))
    least = next(d for d in range(1, q + 1) if block[d:] + block[:d] == block)
    return least % 2 == 1


def check(p):
    q = p + 1
    for length in (p, q):
        for word in product((0, 1), repeat=length):
            samples = tuple(word[(j*p) % length] for j in range(q))
            target = word[1:] + word[:1]
            expected = any(word[i:] + word[:i] == target
                           for i in ((2*m) % length for m in range(length)))
            assert decode(samples) == expected, (p, word, samples)


if __name__ == "__main__":
    for p in range(3, 16, 2):
        check(p)
    print("All binary words of lengths 3 through 16 passed")
