"""Exact transient/cycle search and constructive replay checks."""
import unittest


def triples(n):
    x = y = 0
    for t in range(n):
        y_next = y ^ (t % 2)
        yield x, x ^ y, y_next
        x ^= int(t > 0 and (t & (t - 1)) == 0)
        y = y_next


def minimum(word, reversible=False):
    # A repeated state forces equality of the remaining suffixes.
    for j in range(1, len(word)):
        for i in range(1 if reversible else j):
            if word[j:] == word[i:i + len(word) - j]:
                return j
    return len(word)


def replay(word, size, back):
    state = 0
    for _ in word:
        yield word[state]
        state = state + 1 if state + 1 < size else back


class TestDyadic(unittest.TestCase):
    def test_small_search(self):
        for n in range(1, 30):
            word = list(triples(n))
            for rev in (False, True):
                best = next(j for j in range(1, n + 1)
                            if any(list(replay(word, j, i)) == word
                                   for i in range(1 if rev else j)))
                self.assertEqual(minimum(word, rev), best)

    def test_pulse_endpoints(self):
        for k in range(1, 10):
            p = 2 ** k
            word = list(triples(p + 2))
            self.assertEqual([x ^ y ^ z for x, y, z in word],
                             [i % 2 for i in range(p + 2)])
            self.assertEqual(minimum(word, True), p + 2)
            if p >= 16:
                q = p // 8
                self.assertEqual(minimum(word), 7 * q + 1)
                self.assertEqual(list(replay(word, 7*q+1, q+1)), word)

    def test_constructive_large(self):
        for k in range(1, 15):
            q = 2 ** k
            word = list(triples(8*q+2))
            self.assertEqual(list(replay(word, 7*q+1, q+1)), word)


if __name__ == "__main__":
    unittest.main()
