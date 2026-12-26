"""Arbitrary reply order. The register stores the newest symbol first."""
from itertools import product, combinations
import unittest


def reply(s, a, i, p):
    return s[:i] + s[i+1:] + ((s[i]-a) % p,)


def write(s, a, p):
    return ((s[-1]+a) % p,) + s[:-1]


class ReplyAddress(unittest.TestCase):
    def test_all_operations(self):
        for p, d in product(range(2, 5), range(1, 6)):
            states = set(product(range(p), repeat=d))
            for a in range(p):
                self.assertEqual({write(s, a, p) for s in states}, states)
                for i in range(d):
                    self.assertEqual({reply(s, a, i, p) for s in states}, states)
            for n in range(d+1):
                for q in product(range(p), repeat=n):
                    s = q+(0,)*(d-n)
                    if n < d:
                        for a in range(p):
                            self.assertEqual(write(s, a, p), (a,)+s[:-1])
                    for i, a in enumerate(q):
                        self.assertEqual(reply(s, a, i, p),
                                         q[:i]+q[i+1:]+(0,)*(d-n+1))

    def test_marker(self):
        for d in range(2, 14):
            for i, j in combinations(range(d), 2):
                u, v = [0]*d, [0]*d
                u[i] = v[j] = 1
                self.assertNotEqual(u, v)
                self.assertEqual(u.pop(i), v.pop(j))
                self.assertEqual(u, v)

    def test_all_binary_tag_assignments(self):
        for d in range(1, 6):
            for labels in product(range(d), repeat=d):
                # Force the same reply map to handle each position with that tag.
                # All d marker words return to the same all-blank register.
                images = {(labels[i], reply(tuple(int(j == i) for j in range(d)), 1, i, 2))
                          for i in range(d)}
                self.assertEqual(len(images) == d, len(set(labels)) == d)


if __name__ == "__main__":
    unittest.main()
