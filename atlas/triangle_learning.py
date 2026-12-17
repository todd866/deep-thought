"""Learn signed three-channel constraints from unlabelled binary observations."""
from itertools import combinations


def learn(columns, count):
    """Each channel is a packed integer with one bit per observation."""
    checks = {}
    for i, j, k in combinations(range(len(columns)), 3):
        parity = columns[i] ^ columns[j] ^ columns[k]
        score = count - 2*parity.bit_count()
        if 125*abs(score) > 32*count:
            checks[i, j, k] = int(score < 0)
    return checks


def repair(word, width, checks):
    # Each vote is signed in the frame of the currently observed bit.
    margins = [1]*width
    for (i, j, k), offset in checks.items():
        mismatch = ((word >> i) ^ (word >> j) ^ (word >> k) ^ offset) & 1
        for index in (i, j, k):
            margins[index] += 1-2*mismatch
    if 0 in margins:
        raise ValueError('ambiguous vote')
    return word ^ sum(1 << i for i, m in enumerate(margins) if m < 0)


def certificate(triples, target):
    """Return (True, subset of checks) or (False, invisible offset flip)."""
    rows = {}
    for i, tri in enumerate(triples):
        mask = sum(1 << v for v in tri)
        subset = 1 << i
        while mask:
            j = mask.bit_length()-1
            if j not in rows:
                rows[j] = mask, subset
                break
            row, used = rows[j]
            mask ^= row
            subset ^= used
    subset = 0
    while target:
        j = target.bit_length()-1
        if j not in rows:
            # This free coordinate has nonzero pairing with the residual.
            flip = 1 << j
            for pivot in sorted(rows):
                if (rows[pivot][0] & flip).bit_count() % 2:
                    flip |= 1 << pivot
            return False, flip
        row, used = rows[j]
        target ^= row
        subset ^= used
    return True, subset
