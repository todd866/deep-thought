"""Find a common neutral word for a seven-state signed-area recorder."""

from collections import deque
from itertools import product

from atlas.loop_area import read

STEPS = {"E": (1, 0), "N": (0, 1), "W": (-1, 0), "S": (0, -1)}


def states(spare):
    """The eighth state splits the last remaining unsplit meter state."""
    return frozenset((x, a, tag) for x, a, tag in product(range(2), repeat=3)
                     if spare or (x, a, tag) != (0, 0, 1))


def step(state, move, spare):
    x, a, tag = state
    x, a = read(move, 2, (x, a))
    tag ^= int(move == "E")
    if not spare and (x, a) == (0, 0):
        tag = 0
    return x, a, tag


def run(state, word, spare):
    for move in word:
        state = step(state, move, spare)
    return state


def shortest(max_length, spare=False):
    """Breadth first on exact displacement, area parity and whole image.

    All continuations act identically on equal search keys. At home with
    even area each of the four base labels has returned to itself. An
    image of size four then means one surviving state for each label.
    """
    start = (0, 0, 0, states(spare))
    queue = deque([(start, "")])
    seen = {start}
    while queue:
        (x, y, a, image), word = queue.popleft()
        if (x, y, a) == (0, 0, 0) and len(image) == 4:
            return word
        if len(word) >= max_length:
            continue
        for move, (dx, dy) in STEPS.items():
            new_image = frozenset(step(s, move, spare) for s in image)
            key = (x + dx, y + dy, (a + x*dy) % 2, new_image)
            if key not in seen:
                queue.append((key, word+move))
                seen.add(key)
    return None


if __name__ == "__main__":
    word = shortest(16)
    print("Shortest neutral word:", word)
    for s in sorted(states(False)):
        print(s, "->", run(s, word, False))
