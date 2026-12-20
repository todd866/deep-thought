"""Exact checks for single-pass reversible majority automata."""
from itertools import permutations, product
import unittest


def swapped_yes_perms(n):
    """Return N yes-permutations on Z/(N+1)Z with final output swap (N-1, N)."""
    if n < 3 or n % 2 == 0:
        raise ValueError("n must be an odd integer >= 3")
    width = n + 1
    inc = tuple((s + 1) % width for s in range(width))
    final = tuple(
        n if y == n - 1 else (n - 1 if y == n else y)
        for y in inc
    )
    return (inc,) * (n - 1) + (final,)


def run_pass(bits, yes_perms, start=0):
    """Run one pass with identity on 0 (No) and yes_perms[i] on 1 (Yes)."""
    state = start
    for bit, perm in zip(bits, yes_perms):
        if bit:
            state = perm[state]
    return state


def exhaust_n3(width):
    """Exhaust all triples of yes-permutations at width with No=id and start=0."""
    perms = list(permutations(range(width)))
    valid = []
    symmetric = []
    count_restoring = []

    for p1 in perms:
        s100 = p1[0]
        for p2 in perms:
            s010 = p2[0]
            s110 = p2[s100]
            for p3 in perms:
                s000 = 0
                s001 = p3[0]
                s101 = p3[s100]
                s011 = p3[s010]
                s111 = p3[s110]

                f0 = {s000}
                f1 = {s100, s010, s001}
                f2 = {s110, s101, s011}
                f3 = {s111}

                lo = f0 | f1
                hi = f2 | f3
                is_valid = lo.isdisjoint(hi)
                is_count_restoring = (
                    len(f0 | f1 | f2 | f3) == len(f0) + len(f1) + len(f2) + len(f3)
                )

                if is_count_restoring and not is_valid:
                    raise AssertionError("count-restoring solution must be valid")
                if not is_valid:
                    continue

                triple = (p1, p2, p3)
                valid.append(triple)
                if len(f1) == 1 and len(f2) == 1:
                    symmetric.append(triple)
                if is_count_restoring:
                    count_restoring.append(triple)

    return len(perms) ** 3, valid, symmetric, count_restoring


class ReversibleMajorityTest(unittest.TestCase):
    def test_fixed_updates_without_a_stage_counter(self):
        for n in (3, 5, 7, 9):
            by_count = [set() for _ in range(n + 1)]
            for bits in product((0, 1), repeat=n):
                state = 0
                for bit in bits:
                    if bit:
                        state = (state + 1) % (n + 1)
                    elif state >= n - 1:
                        state = 2 * n - 1 - state
                self.assertEqual(state > n // 2, sum(bits) > n // 2)
                by_count[sum(bits)].add(state)
            self.assertEqual(by_count[n - 1], {n - 1, n})
            self.assertEqual(by_count[n], {n})

    def test_swapped_final_yes_exact_majority_without_count_retention(self):
        for n in (3, 5, 7, 9):
            with self.subTest(n=n):
                width = n + 1
                yes_perms = swapped_yes_perms(n)
                self.assertEqual(len(yes_perms), n)
                for perm in yes_perms:
                    self.assertEqual(sorted(perm), list(range(width)))

                by_count = {k: set() for k in range(n + 1)}
                no_states = set()
                yes_states = set()
                for bits in product((0, 1), repeat=n):
                    count = sum(bits)
                    state = run_pass(bits, yes_perms, start=0)
                    by_count[count].add(state)
                    want = count > n // 2
                    self.assertEqual(state > n // 2, want)
                    (yes_states if want else no_states).add(state)

                self.assertTrue(no_states.isdisjoint(yes_states))
                self.assertEqual(no_states, set(range((n + 1) // 2)))
                self.assertEqual(yes_states, set(range((n + 1) // 2, width)))

                # N and N-1 yes-votes share output state N-1.
                all_yes = (1,) * n
                prefix_yes = (1,) * (n - 1) + (0,)
                suffix_yes = (0,) + (1,) * (n - 1)
                self.assertEqual(run_pass(all_yes, yes_perms), n - 1)
                self.assertEqual(run_pass(prefix_yes, yes_perms), n - 1)
                self.assertEqual(by_count[n] & by_count[n - 1], {n - 1})

                # Same count (N-1 yes-votes) can land in distinct states N-1 and N.
                self.assertEqual(run_pass(suffix_yes, yes_perms), n)
                self.assertEqual(by_count[n - 1], {n - 1, n})

    def test_n3_exhaustive_width_up_to_4(self):
        for width in (1, 2, 3):
            with self.subTest(width=width):
                _, valid, symmetric, count_restoring = exhaust_n3(width)
                self.assertEqual(len(valid), 0)
                self.assertEqual(len(symmetric), 0)
                self.assertEqual(len(count_restoring), 0)

        total, valid, symmetric, count_restoring = exhaust_n3(4)
        self.assertEqual(total, 13824)
        self.assertEqual(len(valid), 288)
        self.assertEqual(len(symmetric), 72)
        self.assertEqual(len(count_restoring), 72)
        # At minimum width 4, a valid solution has symmetric final state iff it restores exact counts.
        self.assertEqual(set(symmetric), set(count_restoring))

        # The swapped-final-yes construction is valid at width 4 yet neither symmetric nor count-restoring.
        swapped = swapped_yes_perms(3)
        self.assertIn(swapped, valid)
        self.assertNotIn(swapped, symmetric)
        self.assertNotIn(swapped, count_restoring)


if __name__ == "__main__":
    unittest.main()
