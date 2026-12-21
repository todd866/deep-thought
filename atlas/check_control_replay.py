"""Exhaust all three-round binary feedback trees, masks and shared tapes."""
from itertools import product


def play(tree, mask, tape):
    actions = outputs = 0
    for i in range(3):
        node = (1 << i) - 1 + outputs
        actions |= ((tree >> node) & 1) << i
        outputs = (tape ^ (actions & mask)) & ((2 << i) - 1)
    return actions, outputs


def check():
    words = range(8)
    trees = range(128)
    runs = {p: [play(p, m, h) for m, h in product(words, repeat=2)] for p in trees}
    for row in runs.values():
        for m in words:
            assert sorted(y for _, y in row[8*m:8*m+8]) == list(words)
    allowed = {(d, m): {k for k in words if not ((m ^ k) & d)}
               for d, m in product(words, repeat=2)}
    for p, q in product(trees, repeat=2):
        possible = {}
        for j, pair in enumerate(zip(runs[p], runs[q])):
            possible.setdefault(pair, set()).add(j // 8)
        for j, pair in enumerate(zip(runs[p], runs[q])):
            difference = pair[0][0] ^ pair[1][0]
            assert possible[pair] == allowed[difference, j // 8]
    print("Passed 1,048,576 paired experiments including all adaptive policies at depth 3.")


if __name__ == "__main__":
    check()
