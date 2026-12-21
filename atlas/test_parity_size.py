"""Enumerate tiny reversible readers for xor-stable error parity."""
from itertools import permutations, product
import unittest

STREAMS = tuple(product(range(2), repeat=3))
STREAMS_TERMINAL_ZERO = tuple(s for s in STREAMS if s[-1] == 0)


def errors(bits, s0, maps, guess):
    """Two transition errors; G is indexed by memory after P_a and the bit b."""
    s = s0
    out = []
    for a, b in zip(bits, bits[1:]):
        s = maps[a][s]
        out.append(guess[s][b] ^ a ^ b)
    return out


def xor_of_errors(bits, s0, maps, guess):
    x = 0
    for e in errors(bits, s0, maps, guess):
        x ^= e
    return x


def protocol_ok(size, maps, guess, streams):
    states = range(size)
    for s0 in states:
        vals = {xor_of_errors(bits, s0, maps, guess) for bits in streams}
        if len(vals) > 1:
            return False
    return True


def all_protocols(size, streams):
    states = tuple(range(size))
    maps_choices = tuple(permutations(states))
    found = []
    for maps in product(maps_choices, repeat=2):
        for table in product(range(2), repeat=2 * size):
            guess = tuple(
                (table[2 * s], table[2 * s + 1]) for s in states
            )
            if protocol_ok(size, maps, guess, streams):
                found.append((maps, guess))
    return found


class ParitySize(unittest.TestCase):
    def test_tiny(self):
        for size in (1, 2, 3):
            for streams in (STREAMS, STREAMS_TERMINAL_ZERO):
                self.assertEqual(all_protocols(size, streams), [])

    def test_both_endpoints(self):
        readers = all_protocols(4, STREAMS)
        self.assertEqual(len(readers), 96)
        for maps, guess in readers:
            scripts = set()
            for s in range(4):
                words = {tuple(errors(t, s, maps, guess)) for t in STREAMS}
                self.assertEqual(len(words), 1)
                scripts.update(words)
                finals = {maps[b][maps[a][s]] for a, b in product(range(2), repeat=2)}
                self.assertEqual(finals, set(range(4)))
            self.assertEqual(len(scripts), 4)

    def test_fixed_endpoint(self):
        readers = all_protocols(4, STREAMS_TERMINAL_ZERO)
        self.assertEqual(len(readers), 960)
        varying = sum(any(len({tuple(errors(t, s, maps, guess))
                               for t in STREAMS_TERMINAL_ZERO}) > 1 for s in range(4))
                      for maps, guess in readers)
        self.assertEqual(varying, 864)


if __name__ == "__main__":
    unittest.main()
