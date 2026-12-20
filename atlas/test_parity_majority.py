"""Exact checks for parity-assisted anytime reversible majority automata."""
from itertools import permutations, product
import math
import unittest


from atlas.test_anytime_majority import run_word


def cyclic_signed_perms(n):
    """Return (+1, -1) cyclic permutations on Z/(N+2)Z."""
    width = n + 2
    yes_perm = tuple((s + 1) % width for s in range(width))
    no_perm = tuple((s - 1) % width for s in range(width))
    return yes_perm, no_perm


def decode_margin(state, parity, n):
    """Recover the signed margin in [-N, N] from (state mod N+2, length % 2) for odd N."""
    width = n + 2
    return state if (state & 1) == parity else state - width


def parity_reachable(yes_perm, no_perm, horizon, start=0, odd_only=False):
    """Return (no_by_parity, yes_by_parity) over unequal-count words of length 1..horizon."""
    no_by_parity = {0: set(), 1: set()}
    yes_by_parity = {0: set(), 1: set()}
    lengths = range(1, horizon + 1, 2) if odd_only else range(1, horizon + 1)
    for length in lengths:
        parity = length & 1
        for bits in product((0, 1), repeat=length):
            ones = sum(bits)
            if 2 * ones == length:
                continue
            state = run_word(bits, yes_perm, no_perm, start=start)
            if 2 * ones > length:
                yes_by_parity[parity].add(state)
            else:
                no_by_parity[parity].add(state)
    return no_by_parity, yes_by_parity


def odd_reachable_dp(yes_perm, no_perm, horizon, start=0):
    """Return (no_odd, yes_odd) for odd lengths 1..horizon via (length, ones) DP."""
    no_odd = set()
    yes_odd = set()
    dp = [{start}]
    for step in range(1, horizon + 1):
        ndp = [set() for _ in range(step + 1)]
        for ones, states in enumerate(dp):
            for state in states:
                ndp[ones].add(no_perm[state])
                ndp[ones + 1].add(yes_perm[state])
        dp = ndp
        if step & 1:
            half = step // 2
            for ones in range(half + 1):
                no_odd.update(dp[ones])
            for ones in range(half + 1, step + 1):
                yes_odd.update(dp[ones])
    return no_odd, yes_odd


def exhaust_odd(width, horizon):
    """Exhaust all (width!)^2 permutation pairs for odd-length majority at odd lengths through 3 or 5."""
    perms = list(permutations(range(width)))
    valid = []
    for y in perms:
        y0 = y[0]
        yy0 = y[y0]
        yyy0 = y[yy0]
        for n in perms:
            n0 = n[0]
            if y0 == n0:
                continue
            nn0 = n[n0]
            nnn0 = n[nn0]
            # Any pair valid on odd lengths {1, 3, 5} must first separate {1, 3}.
            yes3 = {y0, yyy0, n[yy0], y[n[y0]], y[y[n0]]}
            no3 = {n0, nnn0, y[nn0], n[y[n0]], n[n[y0]]}
            if not yes3.isdisjoint(no3):
                continue
            no_odd, yes_odd = odd_reachable_dp(y, n, horizon)
            if yes_odd.isdisjoint(no_odd):
                valid.append((y, n))
    return len(perms) ** 2, valid


class ParityMajorityTest(unittest.TestCase):
    def test_signed_cyclic_and_parity_decode_margins_for_odd_n3_to_n11(self):
        for n in (3, 5, 7, 9, 11):
            with self.subTest(n=n):
                width = n + 2
                yes_perm, no_perm = cyclic_signed_perms(n)

                self.assertEqual(sorted(yes_perm), list(range(width)))
                self.assertEqual(sorted(no_perm), list(range(width)))
                for s in range(width):
                    self.assertEqual(yes_perm[no_perm[s]], s)
                    self.assertEqual(no_perm[yes_perm[s]], s)

                # (margin mod N+2, margin mod 2) injects all signed margins in [-N, N].
                seen_keys = {}
                for margin in range(-n, n + 1):
                    key = (margin % width, margin & 1)
                    self.assertNotIn(key, seen_keys)
                    seen_keys[key] = margin
                    self.assertEqual(decode_margin(key[0], key[1], n), margin)
                self.assertEqual(len(seen_keys), 2 * n + 1)

                # Verify every vote word of length 1..N from start 0.
                reached_margins = set()
                no_by_parity = {0: set(), 1: set()}
                yes_by_parity = {0: set(), 1: set()}
                for length in range(1, n + 1):
                    parity = length & 1
                    for bits in product((0, 1), repeat=length):
                        state = run_word(bits, yes_perm, no_perm, start=0)
                        margin = 2 * sum(bits) - length
                        reached_margins.add(margin)
                        decoded = decode_margin(state, parity, n)
                        self.assertEqual(decoded, margin)
                        if margin == 0:
                            self.assertEqual((state, parity), (0, 0))
                            continue
                        want_yes = margin > 0
                        self.assertEqual(decoded > 0, want_yes)
                        self.assertEqual((state & 1) == parity, want_yes)
                        (yes_by_parity if want_yes else no_by_parity)[parity].add(state)

                self.assertEqual(reached_margins, set(range(-n, n + 1)))
                self.assertTrue(no_by_parity[0].isdisjoint(yes_by_parity[0]))
                self.assertTrue(no_by_parity[1].isdisjoint(yes_by_parity[1]))

    def test_n3_and_n5_impossible_up_to_width_n_plus_1_even_on_odd_lengths(self):
        # Cross-check unrolled N=3 formula and DP against word enumeration on a non-commuting pair.
        y = (1, 2, 0, 4, 3, 5)
        n = (2, 0, 3, 5, 1, 4)
        no3_gen, yes3_gen = parity_reachable(y, n, horizon=3, odd_only=True)
        self.assertEqual(
            yes3_gen[1], {y[0], y[y[y[0]]], n[y[y[0]]], y[n[y[0]]], y[y[n[0]]]}
        )
        self.assertEqual(
            no3_gen[1], {n[0], n[n[n[0]]], y[n[n[0]]], n[y[n[0]]], n[n[y[0]]]}
        )
        no5_gen, yes5_gen = parity_reachable(y, n, horizon=5, odd_only=True)
        no5_dp, yes5_dp = odd_reachable_dp(y, n, horizon=5)
        self.assertEqual((no5_dp, yes5_dp), (no5_gen[1], yes5_gen[1]))

        # N=3: widths 1..4 (up to N+1=4) are impossible even on odd lengths {1, 3}.
        for width in range(1, 5):
            with self.subTest(n=3, width=width):
                total, valid = exhaust_odd(width, 3)
                self.assertEqual(total, math.factorial(width) ** 2)
                self.assertEqual(len(valid), 0)

        # N=3, width=5 (= N+2) is feasible: all 72 odd-valid pairs also work for lengths 1..3.
        total_w5, valid_w5 = exhaust_odd(5, 3)
        self.assertEqual(total_w5, 14400)
        self.assertEqual(len(valid_w5), 72)
        self.assertIn(cyclic_signed_perms(3), valid_w5)
        for yp, np in valid_w5:
            no_all, yes_all = parity_reachable(yp, np, horizon=3)
            self.assertTrue(no_all[0].isdisjoint(yes_all[0]))
            self.assertTrue(no_all[1].isdisjoint(yes_all[1]))

        # N=5: widths 1..6 (up to N+1=6) are impossible even on odd lengths {1, 3, 5}.
        for width in range(1, 7):
            with self.subTest(n=5, width=width):
                total, valid = exhaust_odd(width, 5)
                self.assertEqual(total, math.factorial(width) ** 2)
                self.assertEqual(len(valid), 0)

    def test_n9_same_phase_ambiguous_without_parity(self):
        n = 9
        width = n + 2  # 11
        yes_perm, no_perm = cyclic_signed_perms(n)

        # Explicit witness at phase 2: two yes votes (even length) vs nine no votes (odd length).
        yes_word = (1, 1)
        no_word = (0,) * 9
        self.assertEqual(run_word(yes_word, yes_perm, no_perm), 2)
        self.assertEqual(run_word(no_word, yes_perm, no_perm), 2)
        self.assertNotEqual(len(yes_word) & 1, len(no_word) & 1)
        self.assertEqual(decode_margin(2, len(yes_word) & 1, n), 2)
        self.assertEqual(decode_margin(2, len(no_word) & 1, n), -9)

        # Without parity, every phase in 2..9 is reached by both a yes-majority and no-majority word.
        no_by_parity, yes_by_parity = parity_reachable(yes_perm, no_perm, horizon=n)
        self.assertTrue(no_by_parity[0].isdisjoint(yes_by_parity[0]))
        self.assertTrue(no_by_parity[1].isdisjoint(yes_by_parity[1]))

        ambiguous = (no_by_parity[0] | no_by_parity[1]) & (yes_by_parity[0] | yes_by_parity[1])
        self.assertEqual(ambiguous, set(range(2, width - 1)))


if __name__ == "__main__":
    unittest.main()
