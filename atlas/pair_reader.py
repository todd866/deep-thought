"""Harmonic pairs with a binary BCH outer code. Words are bit masks."""
from math import sqrt

N, T = 1023, 15
BASES = [j for j in range(1, 2*N+1) if (j & -j).bit_length() % 2][:N]
COST = 5 * sum(j*j for j in BASES)
AMPLITUDE = 24000 / sqrt(COST)


def powers():
    x = 1
    for _ in range(N):
        yield x
        x <<= 1
        if x >= 1024:
            x ^= 0x409  # X^10 + X^3 + 1


EXP = list(powers())
LOG = {x: i for i, x in enumerate(EXP)}


def mul(x, y):
    return EXP[(LOG[x]+LOG[y]) % N] if x and y else 0


def checks():
    # Column elimination gives independent null vectors with distinct top bits.
    pivots, basis = {}, []
    for i in range(N):
        v = sum(EXP[i*j % N] << (10*(j//2)) for j in range(1, 2*T, 2))
        word = 1 << i
        while v:
            key = v.bit_length()
            if key not in pivots:
                pivots[key] = v, word
                break
            col, mask = pivots[key]
            v ^= col
            word ^= mask
        if not v:
            basis.append(word)
    return basis


BASIS = checks()


def encode(message):
    if not 0 <= message < 1 << len(BASIS):
        raise ValueError('message out of range')
    word = 0
    for i, mask in enumerate(BASIS):
        if message >> i & 1:
            word ^= mask
    return word


def syndromes(word):
    sums = [0]*(2*T)
    for i in range(N):
        if word >> i & 1:
            for j in range(2*T):
                sums[j] ^= EXP[i*(j+1) % N]
    return sums


def locator(s, d):
    rows = [s[i:i+d+1] for i in range(d)]
    for i in range(d):
        pivot = next((j for j in range(i, d) if rows[j][i]), None)
        if pivot is None:
            return None
        rows[i], rows[pivot] = rows[pivot], rows[i]
        inv = EXP[-LOG[rows[i][i]] % N]
        rows[i] = [mul(x, inv) for x in rows[i]]
        for j in range(d):
            if i != j:
                rows[j] = [x ^ mul(rows[j][i], y) for x, y in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def decode(word):
    s = syndromes(word)
    for d in range(T, -1, -1):
        coeff = locator(s, d)
        if coeff is None:
            continue
        errors = 0
        for i, x in enumerate(EXP):
            y = 1
            for c in reversed(coeff):
                y = mul(y, x) ^ c
            if not y:
                errors |= 1 << i
        if errors.bit_count() == d and not any(syndromes(word ^ errors)):
            corrected = word ^ errors
            return sum(((corrected >> (b.bit_length()-1)) & 1) << i
                       for i, b in enumerate(BASIS))
    raise ValueError('no nearby codeword')


def read(samples):
    if len(samples) != N:
        raise ValueError('expected one complex pair per channel')
    return decode(sum(1 << i for i, (z, w) in enumerate(samples)
                      if (z*z*w.conjugate()).real < 0))
