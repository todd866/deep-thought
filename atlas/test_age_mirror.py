"""Brute force both reversing involutions, with no assumed cycle structure."""
import unittest


def involutions(xs):
    if not xs:
        yield {}
        return
    x = xs[0]
    for y in xs:
        for t in involutions(tuple(z for z in xs if z != x and z != y)):
            yield {**t, x: y, y: x}


def feasible(r, s, messages, n, error):
    # F = R S. Conversely S = R F is an involution for every allowed F.
    # Each mirror pair gets a single display label and an interval of dial values.
    labels = {min(a, r[a]): None for a in range(messages)}
    bounds = {}
    for a in range(messages):
        x = a
        for i in range(1, n + 1):
            x = r[s[x]]
            pair = min(x, r[x])
            if labels.setdefault(pair, a) != a:
                return False
            lo, hi = bounds.get(pair, (0, n + error))
            lo, hi = max(i-error, lo), min(i+error, hi)
            if lo > hi:
                return False
            bounds[pair] = lo, hi
    return True


class AgeMirror(unittest.TestCase):
    def test_all_small_devices(self):
        for m, n, e in ((1, 1, 0), (1, 3, 0), (1, 4, 1), (1, 5, 2),
                        (2, 1, 0), (2, 2, 0), (2, 2, 1)):
            length = max(n + 1, 2*n - 2*e)
            successes = 0
            for size in range(m, m*length + 1):
                maps = list(involutions(tuple(range(size))))
                for r in maps:
                    for s in maps:
                        if not feasible(r, s, m, n, e):
                            continue
                        successes += 1
                        self.assertEqual(size, m * length)
                        for a in range(m):
                            path = [a]
                            for _ in range(2 * length):
                                path.append(r[s[path[-1]]])
                            self.assertEqual(path[-1], a)
                            for i in range(length + 1):
                                self.assertEqual(r[path[i]], path[length - i])
            self.assertGreater(successes, 0)

    def test_exact_dial(self):
        for n in range(1, 201):
            length = 2*n
            word = [min(i, length-i) for i in range(length+1)]
            self.assertEqual(word, list(range(n+1)) + list(reversed(range(n))))
