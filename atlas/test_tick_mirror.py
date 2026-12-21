"""Compare direct sampling with the incoming and outgoing gap formulas."""
from collections import Counter
from fractions import Fraction
from itertools import product
import unittest


def records(word, length):
    size = len(word)
    for order in (word, word[::-1]):
        ticks = [i for i, label in enumerate(order) if label != "."]
        count = len(ticks)
        if not count:
            continue

        def at(j):
            return ticks[j % count] + size * (j // count)

        for origin in range(size):
            start = next((j for j, t in enumerate(ticks) if t > origin), count)
            end = start + length - 1
            clip = "".join(order[at(j) % size] for j in range(start, end + 1))
            yield clip, at(start) - at(start - 1), at(end + 1) - at(end), order[origin] != "."


class PhaseSampling(unittest.TestCase):
    def test_phase_correction(self):
        for n in range(1, 7):
            for word in product(".AB", repeat=n):
                for length in range(1, 6):
                    raw, fixed, event, backwards = (Counter() for _ in range(4))
                    for clip, before, after, tick in records(word, length):
                        raw[clip] += 1
                        fixed[clip] += Fraction(1, before)
                        if tick:
                            event[clip] += 1
                            backwards[clip[::-1]] += after
                    self.assertEqual(raw, backwards)
                    self.assertEqual(fixed, event)
                    self.assertEqual(event, Counter({s[::-1]: v for s, v in event.items()}))

    def test_three_labels(self):
        for k in (0, 1, 2, 7, 97, 997):
            counts = Counter(w for w, *_ in records("ABC" + "." * k, 2))
            self.assertEqual(counts, Counter(AB=k+1, CB=k+1, BC=1, BA=1, AC=1, CA=1))
            best = sum(max(counts[w], counts[w[::-1]]) for w in counts)
            self.assertEqual(Fraction(best, 2 * sum(counts.values())),
                             Fraction(2*k+3, 2*k+6))
