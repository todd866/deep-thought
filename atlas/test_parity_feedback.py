import unittest
from itertools import product
from atlas.parity_feedback import REUSE, best, bits, partitions, ratio
from atlas.parity_ledger import law, binary
from atlas.reset_ledger import joint


class Feedback(unittest.TestCase):
    def test_exact(self):
        self.assertEqual(len(set(partitions(6))), 203)
        self.assertEqual(best((1, 0))[0], 2**10)
        self.assertGreater(best((1, 4))[0], 2**100)
        v, _ = best((1, 3))
        self.assertEqual(v, ratio((1, 3), REUSE))
        # 2^(80 h(1/4)) = 4^80 / 3^60
        self.assertLess(v * 3**60, 4**80 * 2**40)

    def test_partition_tables(self):
        for w in ((1, 0), (1, 4), (1, 3)):
            words = {(t,)+word: mass*w[t]/sum(w)
                     for t in range(2) for word, mass in law(3, .2).items()}
            for a in partitions(6):
                def update(i, s, x):
                    if i == 0:
                        return x
                    if i == 1:
                        return s, x
                    if i == 2:
                        t, p = s
                        return (1, 0) if p and x else (0, a[2*(2*p+x)+t])
                    return s[0]
                loss, reset = joint(words, update)
                self.assertAlmostEqual(reset, binary(.25))
                self.assertAlmostEqual(loss, bits(w, ratio(w, a)))

    def test_two_blocks(self):
        words = law(3, .2)
        stream = {a+b: words[a]*words[b] for a, b in product(words, repeat=2)}

        def update(i, s, x):
            if i == 0:
                return x
            if i == 1:
                return s & x
            if i == 2:
                return 1-s
            if i == 3:
                return s, x
            if i == 4:
                t, p = s
                return p & x, (t & (1-p)) if x else p
            return 1-s[0]

        for word in stream:
            state = 0
            for i, x in enumerate(word):
                state = update(i, state, x)
                if i in (2, 5):
                    self.assertEqual(1-state, word[i-2] & word[i-1])
        loss, reset = joint(stream, update)
        self.assertAlmostEqual(loss, .5 + bits((1, 3), best((1, 3))[0]))
        self.assertAlmostEqual(reset, binary(.25))
