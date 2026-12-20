"""Exact Fraction checks for one-dimensional per-entry cap rigidity over binary words."""
from fractions import Fraction as Q
import unittest

MARGIN = Q(1)


def cap_for(eps):
    """Per-entry squared-correction cap B = 2 + e at unit margin g = 1."""
    return Q(2) + eps


def is_mixed(n, word):
    """Return True iff the n-bit word has at least one yes (1) and one no (0)."""
    return 0 < word < (1 << n) - 1


def permissible_v_interval(u, word, cap, margin=MARGIN):
    """Return exact [low, high] permissible context scalar interval for a mixed word.

    With one-dimensional weights u_i > 0, margin g, and per-entry correction cap B:
    - yes bit i requires u_i * v - c_i >= g with c_i >= 0, hence v >= g / u_i;
    - no bit j requires u_j * v - c_j <= -g with c_j <= B, hence v <= (B - g) / u_j.
    """
    n = len(u)
    if not is_mixed(n, word):
        raise ValueError("word must be mixed (some yes and some no)")
    yes_bounds = [margin / u[i] for i in range(n) if (word >> i) & 1]
    no_bounds = [(cap - margin) / u[j] for j in range(n) if not ((word >> j) & 1)]
    return max(yes_bounds), min(no_bounds)


def witness_corrections(u, word, v, cap, margin=MARGIN):
    """Return valid per-entry corrections c_i in [0, cap] realizing word at scalar v, or None."""
    n = len(u)
    corrections = []
    for i in range(n):
        direct = u[i] * v
        yes = bool((word >> i) & 1)
        if yes:
            if direct < margin:
                return None
            # Minimal valid correction in [0, cap] achieving direct - c >= margin.
            c_i = Q(0)
        else:
            if direct - cap > -margin:
                return None
            # Minimal valid correction in [0, cap] achieving direct - c <= -margin.
            c_i = max(Q(0), direct + margin)
            if c_i > cap:
                return None
        corrections.append(c_i)
    return corrections


def word_is_feasible(u, word, cap, margin=MARGIN):
    """Exact feasibility of a single n-bit word under cap B and margin g."""
    n = len(u)
    if not is_mixed(n, word):
        # All-yes needs v >= max(g / u_i); all-no needs v <= min((B - g) / u_i).
        return True
    low, high = permissible_v_interval(u, word, cap, margin=margin)
    return low <= high


def all_words_feasible(u, eps, margin=MARGIN):
    """Return True iff every n-bit word is realizable at cap B = 2 + eps."""
    cap = cap_for(eps)
    n = len(u)
    return all(word_is_feasible(u, word, cap, margin=margin) for word in range(1 << n))


class CapRigidityTest(unittest.TestCase):
    def assertRealizesWord(self, u, word, v, cap, margin=MARGIN):
        """Assert that scalar v realizes word with explicit corrections c_i in [0, cap]."""
        corr = witness_corrections(u, word, v, cap, margin=margin)
        self.assertIsNotNone(corr)
        self.assertEqual(len(corr), len(u))
        for i, c_i in enumerate(corr):
            self.assertGreaterEqual(c_i, Q(0))
            self.assertLessEqual(c_i, cap)
            score = u[i] * v - c_i
            yes = bool((word >> i) & 1)
            if yes:
                self.assertGreaterEqual(score, margin)
            else:
                self.assertLessEqual(score, -margin)
        return corr

    def test_mixed_state_and_score_endpoints(self):
        for n in range(2, 8):
            for eps in (Q(0), Q(1, 100), Q(1, 2), Q(1)):
                cap = cap_for(eps)
                ratio = 1 + eps
                u = [1 + eps * i / (n - 1) for i in range(n)]
                self.assertTrue(all_words_feasible(u, eps))
                scores = []
                for word in range(1, (1 << n) - 1):
                    low, high = permissible_v_interval(u, word, cap)
                    if eps == 0:
                        self.assertEqual((low, high), (Q(1), Q(1)))
                    for v in (low, high):
                        corr = self.assertRealizesWord(u, word, v, cap)
                        scores.extend(weight * v for weight in u)
                        if eps == 0:
                            self.assertEqual(corr, [0 if word >> i & 1 else 2 for i in range(n)])
                self.assertEqual(min(scores), 1 / ratio)
                self.assertEqual(max(scores), ratio ** 2)
                u[-1] += Q(1, 1000)
                self.assertFalse(all_words_feasible(u, eps))

    def test_two_uniform_words_can_move(self):
        u = [Q(1)] * 5
        self.assertRealizesWord(u, 0, Q(-1), Q(2))
        self.assertRealizesWord(u, 31, Q(2), Q(2))


if __name__ == "__main__":
    unittest.main()
