import math
import unittest


def step(r, phase, x, q, p):
    newphase = (phase + 1) % p
    return q * r + x + int(newphase == 0), newphase


def encode(word, q, p):
    r, phase = 0, 0
    for x in word:
        r, phase = step(r, phase, x, q, p)
    return r, phase


def archive_bound(q, n, p):
    return sum(q**i for i in range(n, -1, -p))


def complete_permutation(partial, size):
    if any(not (0 <= k < size and 0 <= v < size) for k, v in partial.items()):
        return None
    if len(set(partial.values())) != len(partial):
        return None
    used_out = set(partial.values())
    free_in = [i for i in range(size) if i not in partial]
    free_out = [i for i in range(size) if i not in used_out]
    perm = dict(partial)
    perm.update(zip(free_in, free_out))
    return [perm[i] for i in range(size)]


class TestSharpArchiveBound(unittest.TestCase):
    def test_clock_wrap(self):
        for p in (1, 3, 9, 81, 243):
            for n in (0, p-1, p, p+1, 1000):
                self.assertEqual(archive_bound(1, n, p), n//p + 1)
                self.assertEqual((archive_bound(2, n, p)-1).bit_length(), n + (n >= p))

    def test_exhaustive_bound_and_permutations(self):
        for q in range(1, 4):
            for p in range(1, 10):
                fibres = [[] for _ in range(p)]
                layer = [((), 0)]
                for n in range(8):
                    prev_fibres = [list(f) for f in fibres]
                    phase = n % p
                    self.assertEqual(len(layer), q**n)
                    for word, r in layer:
                        self.assertEqual(encode(word, q, p), (r, phase))
                        fibres[phase].append(r)

                    for ranks in fibres:
                        self.assertEqual(sorted(ranks), list(range(len(ranks))))

                    mem = max(r for ranks in fibres for r in ranks) + 1
                    self.assertEqual(mem, archive_bound(q, n, p))

                    fibre_sets = [set(ranks) for ranks in fibres]
                    for ph in range(p):
                        next_ph = (ph + 1) % p
                        for x in range(q):
                            partial = {}
                            for r in prev_fibres[ph]:
                                r_next, ph_next = step(r, ph, x, q, p)
                                self.assertEqual(ph_next, next_ph)
                                self.assertIn(r_next, fibre_sets[next_ph])
                                partial[r] = r_next
                            perm = complete_permutation(partial, mem)
                            self.assertIsNotNone(perm)
                            self.assertEqual(sorted(perm), list(range(mem)))
                            for r, r_next in partial.items():
                                self.assertEqual(perm[r], r_next)

                    if n < 7:
                        layer = [
                            (word + (x,), step(r, phase, x, q, p)[0])
                            for word, r in layer
                            for x in range(q)
                        ]

    def test_naive_modular_extension_counterexample(self):
        for q, n, p, phase, x in [(2, 1, 2, 0, 0), (2, 3, 2, 0, 0)]:
            mem = archive_bound(q, n, p)
            self.assertGreater(math.gcd(q, mem), 1)
            naive = [step(r, phase, x, q, p)[0] % mem for r in range(mem)]
            self.assertEqual(naive[0], naive[mem // q])
            self.assertLess(len(set(naive)), mem)

            active = {}
            layer = [()]
            for length in range(n):
                if length % p == phase:
                    for word in layer:
                        r, ph = encode(word, q, p)
                        self.assertEqual(ph, phase)
                        r_next, _ = encode(word + (x,), q, p)
                        active[r] = r_next
                layer = [word + (sym,) for word in layer for sym in range(q)]

            perm = complete_permutation(active, mem)
            self.assertIsNotNone(perm)
            self.assertEqual(sorted(perm), list(range(mem)))
            for r, r_next in active.items():
                self.assertEqual(perm[r], r_next)


if __name__ == "__main__":
    unittest.main()
