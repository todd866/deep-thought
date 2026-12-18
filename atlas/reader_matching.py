"""Noncrossing, opposite-colour matching on equally spaced circle cells."""


def matching(signs):
    if not signs or any(x not in (-1, 1) for x in signs) or sum(signs):
        raise ValueError("need a nonempty balanced sign word")
    stack, pairs = [], []
    for i, s in enumerate(signs):
        if stack and signs[stack[-1]] != s:
            pairs.append((stack.pop(), i))
        else:
            stack.append(i)
    assert not stack
    return pairs


def steps(signs):
    return sorted(min(j-i, len(signs)-j+i) for i, j in matching(signs))


def bin_counts(signs):
    """Counts for the reflected distance in unit-step bins, scaled by 2N."""
    n = len(signs)//2
    counts = [0]*n
    for d in steps(signs):
        counts[d-1] += 1
        counts[min(d, n-1)] += 1
    return counts
