"""Exact checks for anytime reversible majority automata."""
from itertools import permutations, product
import math
import unittest


def run_word(bits, yes_perm, no_perm, start=0):
    """Apply fixed reversible yes/no permutations to a vote word from start."""
    state = start
    for bit in bits:
        state = yes_perm[state] if bit else no_perm[state]
    return state


def cyclic_signed_perms(n):
    """Return (+1, -1) cyclic permutations on Z/(2N+1)Z."""
    width = 2 * n + 1
    yes_perm = tuple((s + 1) % width for s in range(width))
    no_perm = tuple((s - 1) % width for s in range(width))
    return yes_perm, no_perm


def cyclic_reader(state, n):
    """Fixed majority reader for the (+1, -1) cyclic automaton on Z/(2N+1)Z."""
    return int(1 <= state <= n)


def anytime_reachable(yes_perm, no_perm, horizon, start=0):
    """Return (no_states, yes_states) over unequal-count words of length 1..horizon."""
    no_states = set()
    yes_states = set()
    for length in range(1, horizon + 1):
        for bits in product((0, 1), repeat=length):
            ones = sum(bits)
            if 2 * ones == length:
                continue
            state = run_word(bits, yes_perm, no_perm, start=start)
            if 2 * ones > length:
                yes_states.add(state)
            else:
                no_states.add(state)
    return no_states, yes_states


def fixed_endpoint_reachable(yes_perm, no_perm, length, start=0):
    """Return (no_states, yes_states) over unequal-count words of exact length."""
    no_states = set()
    yes_states = set()
    for bits in product((0, 1), repeat=length):
        ones = sum(bits)
        if 2 * ones == length:
            continue
        state = run_word(bits, yes_perm, no_perm, start=start)
        if 2 * ones > length:
            yes_states.add(state)
        else:
            no_states.add(state)
    return no_states, yes_states


def exhaust_anytime_n3(width):
    """Exhaust all (width!)^2 permutation pairs for anytime majority up to N=3."""
    perms = list(permutations(range(width)))
    valid = []
    for y in perms:
        y0 = y[0]
        yy0 = y[y0]
        yyy0 = y[yy0]
        for n in perms:
            n0 = n[0]
            nn0 = n[n0]
            nnn0 = n[nn0]
            yes_states = {y0, yy0, yyy0, n[yy0], y[n[y0]], y[y[n0]]}
            no_states = {n0, nn0, nnn0, y[nn0], n[y[n0]], n[n[y0]]}
            if yes_states.isdisjoint(no_states):
                valid.append((y, n))
    return len(perms) ** 2, valid


def exhaust_fixed_endpoint_n3(width):
    """Exhaust all (width!)^2 permutation pairs for fixed-endpoint majority at L=3."""
    perms = list(permutations(range(width)))
    valid = []
    for y in perms:
        y0 = y[0]
        yy0 = y[y0]
        yyy0 = y[yy0]
        for n in perms:
            n0 = n[0]
            nn0 = n[n0]
            nnn0 = n[nn0]
            yes_states = {yyy0, n[yy0], y[n[y0]], y[y[n0]]}
            no_states = {nnn0, y[nn0], n[y[n0]], n[n[y0]]}
            if yes_states.isdisjoint(no_states):
                valid.append((y, n))
    return len(perms) ** 2, valid


def exhaust_anytime_n2(width):
    """Exhaust all (width!)^2 permutation pairs for anytime majority up to N=2."""
    perms = list(permutations(range(width)))
    valid = []
    for y in perms:
        yes_states = {y[0], y[y[0]]}
        for n in perms:
            no_states = {n[0], n[n[0]]}
            if yes_states.isdisjoint(no_states):
                valid.append((y, n))
    return len(perms) ** 2, valid


class AnytimeMajorityTest(unittest.TestCase):
    def test_reader_given_length(self):
        for n in (3, 5, 7, 9):
            yes = tuple((s + 1) % (n + 1) for s in range(n + 1))
            no = tuple(range(n + 1))
            for k in range(1, n + 1):
                for bits in product((0, 1), repeat=k):
                    if 2 * sum(bits) != k:
                        self.assertEqual(2 * run_word(bits, yes, no) > k, 2 * sum(bits) > k)

    def test_cyclic_signed_construction_for_n3_to_n9(self):
        for n in range(3, 10):
            with self.subTest(n=n):
                width = 2 * n + 1
                yes_perm, no_perm = cyclic_signed_perms(n)

                self.assertEqual(sorted(yes_perm), list(range(width)))
                self.assertEqual(sorted(no_perm), list(range(width)))
                for s in range(width):
                    self.assertEqual(yes_perm[no_perm[s]], s)
                    self.assertEqual(no_perm[yes_perm[s]], s)

                no_states = set()
                yes_states = set()
                for length in range(1, n + 1):
                    for bits in product((0, 1), repeat=length):
                        state = run_word(bits, yes_perm, no_perm, start=0)
                        ones = sum(bits)
                        if 2 * ones == length:
                            self.assertEqual(state, 0)
                            continue
                        want = int(2 * ones > length)
                        self.assertEqual(cyclic_reader(state, n), want)
                        (yes_states if want else no_states).add(state)

                self.assertEqual(yes_states, set(range(1, n + 1)))
                self.assertEqual(no_states, set(range(n + 1, width)))
                self.assertTrue(yes_states.isdisjoint(no_states))

                # Signed +1/-1 on Z/(2N)Z collides: all-yes and all-no of length N both hit N.
                short = 2 * n
                short_yes = tuple((s + 1) % short for s in range(short))
                short_no = tuple((s - 1) % short for s in range(short))
                self.assertEqual(run_word((1,) * n, short_yes, short_no), n)
                self.assertEqual(run_word((0,) * n, short_yes, short_no), n)

    def test_n3_anytime_impossible_widths_1_to_6_vs_fixed_endpoint_width_4(self):
        # Cross-check unrolled N=3 formulas against the general word enumerator on a non-commuting pair.
        y = (1, 2, 0, 4, 3)
        n = (2, 0, 3, 4, 1)
        no_gen, yes_gen = anytime_reachable(y, n, horizon=3)
        self.assertEqual(yes_gen, {y[0], y[y[0]], y[y[y[0]]], n[y[y[0]]], y[n[y[0]]], y[y[n[0]]]})
        self.assertEqual(no_gen, {n[0], n[n[0]], n[n[n[0]]], y[n[n[0]]], n[y[n[0]]], n[n[y[0]]]})
        no_end_gen, yes_end_gen = fixed_endpoint_reachable(y, n, length=3)
        self.assertEqual(yes_end_gen, {y[y[y[0]]], n[y[y[0]]], y[n[y[0]]], y[y[n[0]]]})
        self.assertEqual(no_end_gen, {n[n[n[0]]], y[n[n[0]]], n[y[n[0]]], n[n[y[0]]]})

        for width in range(1, 7):
            with self.subTest(anytime_width=width):
                total, valid = exhaust_anytime_n3(width)
                self.assertEqual(total, math.factorial(width) ** 2)
                self.assertEqual(len(valid), 0)

        for width in (1, 2, 3):
            with self.subTest(fixed_endpoint_width=width):
                total, valid = exhaust_fixed_endpoint_n3(width)
                self.assertEqual(total, math.factorial(width) ** 2)
                self.assertEqual(len(valid), 0)

        total, valid = exhaust_fixed_endpoint_n3(4)
        self.assertEqual(total, 576)
        self.assertEqual(len(valid), 36)

        # Explicit width-4 witness works at fixed endpoint length 3 but fails anytime N=3.
        yes_inc = (1, 2, 3, 0)
        no_id = (0, 1, 2, 3)
        self.assertIn((yes_inc, no_id), valid)
        no_end, yes_end = fixed_endpoint_reachable(yes_inc, no_id, length=3)
        self.assertEqual(no_end, {0, 1})
        self.assertEqual(yes_end, {2, 3})
        self.assertTrue(no_end.isdisjoint(yes_end))

        no_any, yes_any = anytime_reachable(yes_inc, no_id, horizon=3)
        self.assertEqual(run_word((1,), yes_inc, no_id), 1)
        self.assertEqual(run_word((1, 0, 0), yes_inc, no_id), 1)
        self.assertIn(1, no_any & yes_any)

    def test_negative_control_n2_feasible_at_width_4(self):
        # For N=2, 2N+1 = 5 is NOT required for arbitrary permutation pairs:
        # widths 1..2 fail, while width 3 and width 4 (< 2N+1) are both feasible.
        for width in (1, 2):
            with self.subTest(width=width):
                total, valid = exhaust_anytime_n2(width)
                self.assertEqual(total, math.factorial(width) ** 2)
                self.assertEqual(len(valid), 0)

        total_w3, valid_w3 = exhaust_anytime_n2(3)
        self.assertEqual(total_w3, 36)
        self.assertEqual(len(valid_w3), 8)

        total_w4, valid_w4 = exhaust_anytime_n2(4)
        self.assertEqual(total_w4, 576)
        self.assertEqual(len(valid_w4), 192)

        # Concrete width-4 witness using fixed-point-free permutations (neither is identity):
        # yes: 0<->1, 2<->3; no: 0->2->3->1->0.
        yes_perm = (1, 0, 3, 2)
        no_perm = (2, 0, 3, 1)
        self.assertIn((yes_perm, no_perm), valid_w4)
        self.assertEqual(sorted(yes_perm), [0, 1, 2, 3])
        self.assertEqual(sorted(no_perm), [0, 1, 2, 3])

        no_states, yes_states = anytime_reachable(yes_perm, no_perm, horizon=2)
        self.assertEqual(yes_states, {0, 1})
        self.assertEqual(no_states, {2, 3})
        self.assertTrue(no_states.isdisjoint(yes_states))

        # Fixed reader (state in {0, 1}) decodes every unequal-count word of length 1..2;
        # ties (0, 1) and (1, 0) are ignored.
        for length in (1, 2):
            for bits in product((0, 1), repeat=length):
                ones = sum(bits)
                if 2 * ones == length:
                    continue
                state = run_word(bits, yes_perm, no_perm, start=0)
                self.assertEqual(int(state in yes_states), int(2 * ones > length))

        # By contrast, requiring no = yes^{-1} forces width 5 = 2*2+1 even for N=2.
        inverse_valid_w4 = [
            pair for pair in valid_w4
            if all(pair[1][pair[0][s]] == s for s in range(4))
        ]
        self.assertEqual(len(inverse_valid_w4), 0)


if __name__ == "__main__":
    unittest.main()
