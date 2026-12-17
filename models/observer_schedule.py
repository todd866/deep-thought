"""External commands are independent of all readings and the fault rate."""


def commands(k):
    if k < 1:
        raise ValueError
    for bit, radius in enumerate((9, 4)):
        for _ in range(k**k):
            for value, pair in enumerate(((1, radius), (3, 3))):
                for j in range(2*k):
                    yield pair[j % 2], bit, value, j == 2*k-1


def step(state, command, fired):
    """Low two bits record comparison answers. Bit 2 flags a failed block."""
    _, bit, value, last = command
    failed = state & 4 or not fired
    if not last:
        return state | 4 if failed else state
    answer = state & 3
    return answer if failed else (answer & ~(1 << bit)) | (value << bit)


def guess(state):
    return 1 + (state & 1) + ((state >> 1) & 1)
