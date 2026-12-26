"""Decode a two-lap wire observation. Each sample is one packet-presence bit."""


def _checked(samples):
    word = tuple(samples)
    n, remainder = divmod(len(word), 2)
    if not n or remainder:
        raise ValueError("supply two equally long, nonempty laps")
    if any(x not in (0, 1) for x in word):
        raise ValueError("each observation must be a bit")
    if any(not word[i] and not word[n+i] for i in range(n)):
        raise ValueError("a wire slot cannot be vacant on both visits")
    return word, n


def recover_slots(samples):
    """Return physical slots in order, given an aligned playback window."""
    word, n = _checked(samples)
    trit = {(1, 0): 0, (1, 1): 1, (0, 1): 2}
    return tuple(trit[word[i], word[n+i]] for i in reversed(range(n)))


def _least_start(word):
    """Find a lexicographically least rotation by eliminating losing starts."""
    size = len(word)
    doubled = word + word
    i, j, offset = 0, 1, 0
    while i < size and j < size and offset < size:
        a, b = doubled[i+offset], doubled[j+offset]
        if a == b:
            offset += 1
            continue
        # A losing rotation also rules out starts along the equal prefix.
        if a > b:
            i += offset + 1
            if i == j:
                i += 1
        else:
            j += offset + 1
            if i == j:
                j += 1
        offset = 0
    return min(i, j)


def phase_eight(samples):
    """Phase at the first sample, independent of the launch origin.

    The window has exactly two laps. The caller supplies the lap length
    implicitly through the window size and guarantees post-write operation.
    """
    word, n = _checked(samples)
    if n % 8 != 4:
        raise ValueError("the eight-phase theorem requires N = 4 mod 8")
    if all(word):
        raise ValueError("the occupied signal is constant")
    return -_least_start(word) % 8
