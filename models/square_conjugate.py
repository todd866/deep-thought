"""Accessible sign moments for quarter-turn Bell pairs with real block effects."""
from itertools import product


def visible(edges, mask):
    """Each active edge must be in an even-size active component."""
    if mask < 0 or mask >= 1 << len(edges):
        raise ValueError("mask outside the register")
    incident = {}
    for i, pair in enumerate(edges):
        if mask >> i & 1:
            for vertex in enumerate(pair):
                incident.setdefault(vertex, []).append(i)
    remaining = {i for i in range(len(edges)) if mask >> i & 1}
    while remaining:
        stack = [remaining.pop()]
        count = 0
        while stack:
            i = stack.pop()
            count += 1
            for vertex in enumerate(edges[i]):
                for j in incident.pop(vertex, ()):
                    if j in remaining:
                        remaining.remove(j)
                        stack.append(j)
        if count % 2:
            return False
    return True


def pauli_masks(edges):
    """Enumerate nonzero Pauli products. A paired Z has no sign dependence."""
    for word in product(("II", "ZZ", "XY", "YX"), repeat=len(edges)):
        odd = set()
        mask = 0
        for i, pair in enumerate(word):
            for side, letter in enumerate(pair):
                if letter == "Y":
                    odd.symmetric_difference_update({(side, edges[i][side])})
                    mask |= 1 << i
        if not odd:
            yield mask


def relative(word):
    if not word:
        raise ValueError("need at least one copy")
    return tuple(x ^ word[0] for x in word[1:])


def corrected(word):
    """Real diagonal correction on Alice. Return phase exponent and local labels."""
    k = sum(word)
    return (k + 2 * ((k // 2) % 2)) % 4, (k % 2, *word[1:])
