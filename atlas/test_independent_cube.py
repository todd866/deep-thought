"""Exact Fraction checks for the 2^(n-d) independent tied-word cube at cap 2*gamma."""
from fractions import Fraction as Q
from itertools import product
import unittest

GAMMA = Q(1)
CAP = 2 * GAMMA


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def question_rows(n, d):
    """Build d standard basis rows plus n-d positive rational rows summing to 1."""
    pivots = [[Q(1 if c == p else 0) for c in range(d)] for p in range(d)]
    extras = []
    for r in range(n - d):
        weights = [c + 1 + r for c in range(d)]
        total = sum(weights)
        extras.append([Q(w, total) for w in weights])
    return pivots + extras


def relation_for_bits(u, d, bits):
    """Set extra coeffs to +/-1 and pivot coeffs to negative weighted sums."""
    extra_z = [Q(1) if bit else Q(-1) for bit in bits]
    pivot_z = [
        -sum((extra_z[j] * u[d + j][p] for j in range(len(bits))), Q(0))
        for p in range(d)
    ]
    return pivot_z + extra_z


class IndependentCubeTest(unittest.TestCase):
    def assertValidWord(self, word, direct, corr):
        for bit, score, c_i in zip(word, direct, corr):
            self.assertGreaterEqual(c_i, Q(0))
            self.assertLessEqual(c_i, CAP)
            if bit:
                self.assertGreaterEqual(score - c_i, GAMMA)
            else:
                self.assertLessEqual(score - c_i, -GAMMA)

    def test_independent_cube_all_dimensions(self):
        for n in range(3, 11):
            for d in range(1, n):
                u = question_rows(n, d)
                self.assertEqual(len(u), n)
                for row in u[d:]:
                    self.assertTrue(all(entry > 0 for entry in row))
                    self.assertEqual(sum(row, Q(0)), Q(1))

                v_tied = [GAMMA] * d
                direct_tied = [dot(row, v_tied) for row in u]
                self.assertEqual(direct_tied, [GAMMA] * n)

                all_bits = list(product((False, True), repeat=n - d))
                words = set()
                projections = set()

                for bits in all_bits:
                    z = relation_for_bits(u, d, bits)

                    # Relation sum_i z_i u_i = 0 and balanced coefficient sum_i z_i = 0.
                    for c in range(d):
                        self.assertEqual(
                            sum((z[i] * u[i][c] for i in range(n)), Q(0)), Q(0)
                        )
                    self.assertEqual(sum(z, Q(0)), Q(0))

                    word = tuple(zi > 0 for zi in z)
                    for zi, bit in zip(z, word):
                        if zi != 0:
                            self.assertEqual(bit, zi > 0)
                    self.assertEqual(word[d:], bits)
                    words.add(word)
                    projections.add(word[d:])

                    # Valid realization and forced tie via nonnegative signed deviations.
                    corr = [Q(0) if bit else CAP for bit in word]
                    self.assertValidWord(word, direct_tied, corr)
                    devs = [z[i] * (direct_tied[i] - GAMMA) for i in range(n)]
                    self.assertTrue(all(dev >= 0 for dev in devs))
                    self.assertEqual(sum(devs, Q(0)), Q(0))
                    for i, zi in enumerate(z):
                        if zi != 0:
                            self.assertEqual(devs[i], Q(0))
                            self.assertEqual(direct_tied[i], GAMMA)
                            self.assertEqual(corr[i], Q(0) if word[i] else CAP)

                    # Any coordinate shift off v_tied preserves zero sum and violates a bound.
                    for c in range(d):
                        for delta in (Q(1, 5), Q(-1, 5)):
                            v_alt = list(v_tied)
                            v_alt[c] += delta
                            devs_alt = [
                                z[i] * (dot(u[i], v_alt) - GAMMA) for i in range(n)
                            ]
                            self.assertEqual(sum(devs_alt, Q(0)), Q(0))
                            self.assertLess(min(devs_alt), Q(0))

                self.assertEqual(len(words), 1 << (n - d))
                self.assertEqual(projections, set(all_bits))

    def test_duplicate_rows_attain_only_two_tied_patterns(self):
        u = (Q(1), Q(1))
        states = {
            (False, False): Q(-1),
            (False, True): Q(1),
            (True, False): Q(1),
            (True, True): Q(2),
        }
        expected_corr = {
            (False, False): [Q(0), Q(0)],
            (False, True): [Q(2), Q(0)],
            (True, False): [Q(0), Q(2)],
            (True, True): [Q(0), Q(0)],
        }

        tied_any = set()
        tied_all = set()
        for word, v in states.items():
            direct = [ui * v for ui in u]
            corr = [
                Q(0) if bit else max(Q(0), score + GAMMA)
                for bit, score in zip(word, direct)
            ]
            self.assertEqual(corr, expected_corr[word])
            self.assertValidWord(word, direct, corr)
            if any(score == GAMMA for score in direct):
                tied_any.add(word)
            if all(score == GAMMA for score in direct):
                tied_all.add(word)

        self.assertEqual(tied_any, {(False, True), (True, False)})
        self.assertEqual(tied_all, {(False, True), (True, False)})

        for word, z in (
            ((False, True), (Q(-1), Q(1))),
            ((True, False), (Q(1), Q(-1))),
        ):
            self.assertEqual(sum((zi * ui for zi, ui in zip(z, u)), Q(0)), Q(0))
            self.assertEqual(sum(z, Q(0)), Q(0))
            v_ok = states[word]
            devs_ok = [zi * (ui * v_ok - GAMMA) for zi, ui in zip(z, u)]
            self.assertTrue(all(dev >= 0 for dev in devs_ok))
            self.assertEqual(sum(devs_ok, Q(0)), Q(0))
            for v_bad in (Q(-1), Q(2)):
                devs_bad = [zi * (ui * v_bad - GAMMA) for zi, ui in zip(z, u)]
                self.assertEqual(sum(devs_bad, Q(0)), Q(0))
                self.assertLess(min(devs_bad), Q(0))


if __name__ == "__main__":
    unittest.main()
