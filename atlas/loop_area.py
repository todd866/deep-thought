"""State-only area readers and a weaker, one-square orientation test."""

from itertools import permutations, product


def read(word, modulus, start=(0, 0)):
    """The register sees one direction per interaction, never the grid position."""
    if type(modulus) is not int or modulus < 1:
        raise ValueError("need a positive integer modulus")
    x, phase = start
    for c in word:
        if c == "E":
            x += 1
        elif c == "W":
            x -= 1
        elif c == "N":
            phase += x
        elif c == "S":
            phase -= x
        else:
            raise ValueError("unknown move")
        x %= modulus
        phase %= modulus
    return x, phase


def geometry(word):
    """Independent shoelace calculation using external coordinates, for tests."""
    x = y = twice = 0
    for c in word:
        dx, dy = {"E": (1, 0), "W": (-1, 0), "N": (0, 1), "S": (0, -1)}[c]
        twice += x*dy - y*dx
        x, y = x+dx, y+dy
    if x or y:
        raise ValueError("area test requires a closed walk")
    return twice // 2


def reverse(word):
    return word.translate(str.maketrans("ENWS", "WSEN"))[::-1]


def rotations(word):
    return tuple(word[i:] + word[:i] for i in range(len(word)))


def square_outputs(east, north):
    """Only one square, unknown starting corner, memory prepared at state 0."""
    states = tuple(range(len(east)))
    if tuple(sorted(east)) != states or tuple(sorted(north)) != states:
        raise ValueError("expected two permutations of one state space")
    gate = {"E": east, "N": north, "W": [east.index(i) for i in states],
            "S": [north.index(i) for i in states]}

    def run(word):
        q = 0
        for c in word:
            q = gate[c][q]
        return q

    return tuple({run(w) for w in rotations(word)} for word in ("ENWS", "NESW"))


def one_square(n):
    """Find a pair of reversible gates separating both sets of four starting corners."""
    if n < 1:
        raise ValueError("need a state")
    for pair in product(permutations(range(n)), repeat=2):
        left, right = square_outputs(*pair)
        if left.isdisjoint(right):
            return pair
    return None
