"""Count joint outputs for every valid two-step reader on four states."""
import unittest
from collections import Counter
from itertools import product

from atlas.test_parity_size import STREAMS_TERMINAL_ZERO, all_protocols, errors


def output_counts(maps, guess, weights):
    counts = Counter()
    for s, stream in product(range(4), STREAMS_TERMINAL_ZERO):
        a, b, _ = stream
        final = maps[b][maps[a][s]]
        e = tuple(errors(stream, s, maps, guess))
        counts[e, final] += weights[s]
    return counts


class WindowLaw(unittest.TestCase):
    def test_joint_distribution(self):
        readers = all_protocols(4, STREAMS_TERMINAL_ZERO)
        self.assertEqual(len(readers), 960)
        for maps, guess in readers:
            labels = [sum(errors((0, 0, 0), s, maps, guess)) % 2 for s in range(4)]
            self.assertEqual(sorted(labels), [0, 0, 1, 1])
            for weights in ((3, 1), (1, 1), (1, 0)):
                counts = output_counts(maps, guess, [weights[a] for a in labels])
                for e, y in product(product(range(2), repeat=2), range(4)):
                    self.assertEqual(counts[e, y], weights[e[0] ^ e[1]])

    def test_preparation_matters(self):
        # Park a spectator bit that never enters the four-state mechanism.
        # Biasing that bit breaks uniformity within each parity class.
        maps, guess = all_protocols(4, STREAMS_TERMINAL_ZERO)[0]
        maps = tuple(tuple(p[s % 4] + 4*(s//4) for s in range(8)) for p in maps)
        guess = guess + guess
        finals = Counter()
        for s, stream in product(range(8), STREAMS_TERMINAL_ZERO):
            a, b, _ = stream
            e = errors(stream, s, maps, guess)
            self.assertEqual(sum(e) % 2, sum(errors((0, 0, 0), s, maps, guess)) % 2)
            finals[maps[b][maps[a][s]]] += 3 if s < 4 else 1
        self.assertEqual(sum(finals[y] for y in range(4))*4, 3*sum(finals.values()))


if __name__ == "__main__":
    unittest.main()
