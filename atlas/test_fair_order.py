"""Finite checks of the fair order and the first opportunity to transmit."""
from collections import Counter
from itertools import permutations, product
from random import Random
import unittest


SITES = tuple(product(range(4), repeat=3))
BLACK, WHITE = (tuple(i for i, x in enumerate(SITES) if sum(x) % 2 == c)
                for c in (0, 1))
NEAR = tuple(tuple(j for j, y in enumerate(SITES)
                   if sum(min(abs(a - b), 4 - abs(a - b))
                          for a, b in zip(x, y)) == 1) for x in SITES)
BLOCK = BLACK * 6 + WHITE * 6
PERMS = tuple(permutations(range(3)))


def trace(config, gates):
    state = list(config)
    log = []
    for i in BLOCK:
        key = sum(state[j] * 3**k for k, j in enumerate(NEAR[i]))
        state[i] = gates[i][key][state[i]]
        # All changes on white, including the time of each possible change.
        if i in WHITE:
            log.append((i, state[i]))
    return tuple(state), log


def relay(state, action, source):
    first, second = state

    def exchange(parent, child):
        if parent is None or child not in (parent, None):
            return child
        return parent if child is None else None

    if action == 'r':
        return exchange(source, first), second
    return first, exchange(first, second)


def output(state, word, source):
    yield state[1]
    for action in word:
        state = relay(state, action, source)
        yield state[1]


class FairOrder(unittest.TestCase):
    def test_balanced_cycle(self):
        self.assertEqual(Counter(BLOCK), Counter({i: 6 for i in range(64)}))
        self.assertTrue(all(a != b for a, b in zip(BLOCK, BLOCK[1:] + BLOCK[:1])))
        for i in range(64):
            visits = [t for t, j in enumerate(BLOCK * 2) if i == j]
            self.assertEqual(max(b - a for a, b in zip(visits, visits[1:])), 224)
            self.assertEqual(len(NEAR[i]), 6)
            self.assertTrue(all((i in BLACK) != (j in BLACK) for j in NEAR[i]))

    def test_local_history_in_a_moving_network(self):
        rng = Random(87632)
        for _ in range(3):
            gates = [[rng.choice(PERMS) for _ in range(3**6)] for _ in SITES]
            s = tuple(rng.randrange(3) for _ in SITES)
            final, log = trace(s, gates)
            self.assertEqual(final, s)
            self.assertTrue(any(value != s[i] for i, value in log))
            for source in BLACK:
                z = list(s)
                z[source] = (z[source] + 1) % 3
                last, other = trace(z, gates)
                self.assertEqual(last, tuple(z))
                for (i, a), (j, b) in zip(log, other):
                    self.assertEqual(i, j)
                    if i not in NEAR[source]:
                        self.assertEqual(a, b)

    def test_relay_inverts_and_stays_sound(self):
        for source in (False, True):
            for s in product((None, False, True), repeat=2):
                for a in 'ro':
                    self.assertEqual(relay(relay(s, a, source), a, source), s)
            reachable = {(None, None)}
            while True:
                new = {relay(s, a, source) for s in reachable for a in 'ro'}
                if new <= reachable:
                    break
                reachable |= new
            self.assertEqual(reachable, set(product((None, source), repeat=2)))

    def test_a_shortest_forcing_word_and_a_fair_failure(self):
        for source in (False, True):
            states = list(product((None, source), repeat=2))
            self.assertEqual(set(output((None, None), 'rroo' * 20, source)), {None})
            for n in range(4):
                hits = [''.join(w) for w in product('ro', repeat=n)
                        if all(source in output(s, w, source) for s in states)]
                self.assertEqual(hits, ['oro'] if n == 3 else [])


if __name__ == '__main__':
    unittest.main()
