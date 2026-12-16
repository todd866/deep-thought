"""Classify all unordered qubit projective reply menus in the square.

An edge bit is set for a varying entry. The base word gives the reply
on the first eigenstate, so a varying bit also records its orientation.
The second reply is obtained by XOR with the edge mask.
"""
from collections import Counter
from itertools import combinations_with_replacement, product


def menus(columns):
    words = [i for i in range(8) if i.bit_count() % 2 == int(columns)]
    return tuple((a, a ^ b) for a, b in combinations_with_replacement(words, 2))


def tables(columns):
    def place(i, word):
        return sum(((word >> j) & 1) << (3*j+i if columns else 3*i+j)
                   for j in range(3))
    for lines in product(menus(columns), repeat=3):
        yield tuple(sum(place(i, word) for i, word in enumerate(seq))
                    for seq in zip(*lines))


def classify(alice, bob):
    a, ma = alice
    b, mb = bob
    # Deterministic conflict costs one whole cell. Mismatched types
    # cost half a cell each because either local qubit is maximally mixed.
    if (a ^ b) & ~(ma | mb):
        return "constant conflict"
    if ma != mb:
        if (ma ^ mb).bit_count() < 2:
            raise AssertionError("unpaired varying entry")
        return "unmatched"
    edges = ma.bit_count()
    if edges not in (4, 6) or ((a ^ b) & ma).bit_count() % 2 != 1:
        raise AssertionError("expected one cycle with odd sign parity")
    return f"cycle {edges}"


def census():
    return Counter(classify(a, b) for a, b in product(tables(False), tables(True)))


if __name__ == "__main__":
    print(census())
