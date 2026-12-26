import unittest
from collections import Counter
from itertools import product


class TestOptimal(unittest.TestCase):
    def test_best_guess(self):
        for n in (4, 5):
            for w in product(range(4), repeat=n):
                if not sum(w):
                    continue
                hist = [{}, {}, {}]
                for d,r,e in product(range(n), repeat=3):
                    x,y = (r+d)%n, (r+2*d+e)%n
                    for table, obs in zip(hist, (x,y,(x,y))):
                        table.setdefault(obs, Counter())[d] += w[e]
                best = [sum(max(c.values()) for c in h.values()) for h in hist]
                self.assertEqual(best, [n*sum(w), n*sum(w), n*n*max(w)])

class TestReferenceTrajectories(unittest.TestCase):
    def test_launch_and_wrap(self):
        for e in range(4):
            for origin in range(4):
                wait = (-origin) % 4
                for r in range(4):
                    x, y = r, (r + e) % 4
                    for _ in range(wait):
                        x, y = (x + 1) % 4, (y + 2) % 4
                    self.assertEqual((x - y + e) % 4, origin)
                    start = x, y
                    for _ in range(4):
                        x, y = (x + 1) % 4, (y + 2) % 4
                    self.assertEqual(start, (x,y))

    def test_equal_speeds_leave_pair_blind(self):
        for offset in range(4):
            for wait in range(4):
                possible = {((r+wait) % 4, (r+offset+wait) % 4) for r in range(4)}
                self.assertEqual(possible, {(r, (r+offset) % 4) for r in range(4)})

class TestUnlabelledPairs(unittest.TestCase):
    def test_all_integer_priors(self):
        from collections import Counter
        from itertools import product
        from math import log2

        for weights in product(range(4), repeat=4):
            total = sum(weights)
            if total == 0:
                continue
            initial, final, joint = Counter(), Counter(), Counter()
            for d, r, e in product(range(4), repeat=3):
                start = (r, (r+e) % 4)
                out = ((r+d) % 4, (r+e+2*d) % 4)
                initial[start] += weights[e]
                final[out] += weights[e]
                joint[(d, out)] += weights[e]
            self.assertEqual(final, Counter({k: total for k in product(range(4), repeat=2)}))

            def entropy(table):
                probs = (n / sum(table.values()) for n in table.values() if n)
                return -sum(p * log2(p) for p in probs)

            self.assertAlmostEqual(4 - entropy(initial), 2 + entropy(final) - entropy(joint))

class TestSenderIntegration(unittest.TestCase):
    def test_minimum_sender_joint_recovery(self):
        if __package__:
            from .test_launch_delay import build_system
        else:
            from test_launch_delay import build_system
        _, slots, step, _, flag = build_system(3)
        self.assertEqual(slots, 128)
        stops = set()
        for a in range(4):
            for r in range(4):
                for e in range(4):
                    z = (a, 0)
                    x, y = r, (r+e) % 4
                    for _ in range(4):
                        if flag[z]:
                            break
                        z = step[z]
                        x, y = (x+1) % 4, (y+2) % 4
                    self.assertTrue(flag[z])
                    stops.add(z)
                    self.assertEqual((e+x-y) % 4, a)
        self.assertEqual(len(stops), 1)


if __name__ == "__main__":
    unittest.main()
