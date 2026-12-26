from collections import defaultdict
from math import comb
import unittest


def layers(n):
    yield ['']
    row = ['']
    for _ in range(n):
        row = [w+s for w in row for s in '+-' if not (s == '-' and w.endswith('-'))]
        yield row


def pos(w):
    return len(w)-2*w.count('-')


def bound(n):
    return max(comb(n+1-k, k) for k in range((n+1)//2+1))


def construct(n):
    # The longest representative has length n or n-1, fixed by endpoint parity.
    reps = defaultdict(dict)
    for row in layers(n):
        for w in row:
            bucket = reps[pos(w)]
            key = '-+'*((n-len(w))//2)+w
            bucket.setdefault(key, len(bucket))
    width = bound(n)
    assert max(map(len, reps.values())) == width

    def code(w):
        return reps[pos(w)]['-+'*((n-len(w))//2)+w]

    partial = defaultdict(dict)
    for row in layers(n):
        for w in row:
            if w:
                prev = w[:-1]
                f = partial[pos(prev), w[-1]]
                assert f.setdefault(code(prev), code(w)) == code(w)
    slots = set(range(width))
    for f in partial.values():
        assert len(f) == len(set(f.values()))
        f.update(zip(sorted(slots-f.keys()), sorted(slots-set(f.values()))))
        assert set(f) == set(f.values()) == slots
    return reps, partial, code


class PeakFibre(unittest.TestCase):
    def test_endpoints(self):
        for n in range(17):
            reps, transitions, code = construct(n)
            for row in layers(n):
                seen = set()
                for w in row:
                    x, i = pos(w), code(w)
                    self.assertNotIn((x, i), seen)
                    seen.add((x, i))
                    self.assertEqual(w.endswith('-'), list(reps[x])[i].endswith('-'))
                    if w:
                        y = pos(w[:-1])
                        self.assertEqual(transitions[y,w[-1]][code(w[:-1])], i)

    def test_same_peak(self):
        for n, row in enumerate(layers(18)):
            for k in range((n+1)//2+1):
                paths = [w+'+' for w in row if w.count('-') == k]
                self.assertEqual(len(paths), comb(n+1-k, k))
                for w in paths:
                    self.assertEqual(max(pos(w[:j]) for j in range(len(w)+1)), n+1-2*k)


if __name__ == '__main__':
    for n in (10, 20, 100):
        m, k = max((comb(n-k, k), k) for k in range(n//2+1))
        print(n, bound(n), m, k, n-2*k)
    unittest.main()
