import itertools
import unittest

STATES = tuple((a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1))
STATE_TO_IDX = {s: i for i, s in enumerate(STATES)}


def is_pos_pow2(t: int) -> bool:
    return t > 0 and (t & (t - 1)) == 0


def generate_triples(n_transitions: int) -> list[tuple[int, int, int]]:
    x = 0
    y = 0
    out = []
    for t in range(n_transitions + 1):
        out.append((x, x ^ y, y ^ (t & 1)))
        if is_pos_pow2(t):
            x ^= 1
        if t & 1:
            y ^= 1
    return out


def free_forecast(triple: tuple[int, int, int]) -> tuple[int, int, int]:
    x, u, v = triple
    return (x, x ^ v, v ^ (1 ^ x ^ u ^ v))


def flip_first_two(triple: tuple[int, int, int]) -> tuple[int, int, int]:
    a, b, c = triple
    return (a ^ 1, b ^ 1, c)


FREE_PERM = tuple(STATE_TO_IDX[free_forecast(s)] for s in STATES)


def transition_counts(seq: list[tuple[int, int, int]], horizon: int) -> list[list[int]]:
    counts = [[0] * 8 for _ in range(8)]
    for t in range(horizon):
        counts[STATE_TO_IDX[seq[t]]][STATE_TO_IDX[seq[t + 1]]] += 1
    return counts


def replay_forced_changes(
    seq: list[tuple[int, int, int]], horizon: int, update_map: tuple[int, ...]
) -> int:
    state = STATE_TO_IDX[seq[0]]
    forced = 0
    for t in range(horizon):
        pred = update_map[state]
        actual = STATE_TO_IDX[seq[t + 1]]
        if pred != actual:
            forced += 1
            state = actual
        else:
            state = pred
    return forced


def min_forced_modal(counts: list[list[int]], horizon: int) -> tuple[int, tuple[int, ...]]:
    modal_map = tuple(max(range(8), key=lambda j, row=row: row[j]) for row in counts)
    matches = sum(counts[i][modal_map[i]] for i in range(8))
    return horizon - matches, modal_map


def min_forced_permutation(
    counts: list[list[int]], horizon: int
) -> tuple[int, list[tuple[int, ...]]]:
    c0, c1, c2, c3, c4, c5, c6, c7 = counts
    best_matches = -1
    best_perms: list[tuple[int, ...]] = []
    for p in itertools.permutations(range(8)):
        m = (
            c0[p[0]] + c1[p[1]] + c2[p[2]] + c3[p[3]]
            + c4[p[4]] + c5[p[5]] + c6[p[6]] + c7[p[7]]
        )
        if m > best_matches:
            best_matches = m
            best_perms = [p]
        elif m == best_matches:
            best_perms.append(p)
    return horizon - best_matches, best_perms


def is_free_uniquely_modal(counts: list[list[int]]) -> bool:
    for i, target in enumerate(FREE_PERM):
        row = counts[i]
        c = row[target]
        if any(row[j] >= c for j in range(8) if j != target):
            return False
    return True


class TestTripleReplay(unittest.TestCase):
    def test_six_disjoint_witnesses(self):
        seq = generate_triples(33)
        pairs = [(1,9), (2,6), (4,0), (8,20), (16,12), (32,28)]
        self.assertEqual(len(set(seq[5:13])), 8)
        self.assertEqual(len({t for pair in pairs for t in pair}), 12)
        for i, j in pairs:
            self.assertEqual(seq[i], seq[j])
            self.assertNotEqual(seq[i+1], seq[j+1])

    def test_horizon_512_all_outputs_and_minimal_forced_changes(self) -> None:
        horizon = 512
        seq = generate_triples(horizon)
        self.assertEqual(len(set(seq[:horizon])), 8)
        self.assertEqual(len(set(seq)), 8)

        counts = transition_counts(seq, horizon)
        expected_pulses = sum(1 for t in range(horizon) if is_pos_pow2(t))

        forced_modal, modal_map = min_forced_modal(counts, horizon)
        forced_perm, best_perms = min_forced_permutation(counts, horizon)

        self.assertTrue(is_free_uniquely_modal(counts))
        self.assertEqual(modal_map, FREE_PERM)
        self.assertEqual(best_perms, [FREE_PERM])
        self.assertEqual(forced_modal, expected_pulses)
        self.assertEqual(forced_perm, expected_pulses)
        self.assertEqual(replay_forced_changes(seq, horizon, modal_map), forced_modal)
        self.assertEqual(replay_forced_changes(seq, horizon, best_perms[0]), forced_perm)

    def test_earliest_uniquely_modal_horizon_through_1024(self) -> None:
        max_horizon = 1024
        seq = generate_triples(max_horizon)
        counts = [[0] * 8 for _ in range(8)]
        unique_modal = [False] * (max_horizon + 1)

        for h in range(1, max_horizon + 1):
            counts[STATE_TO_IDX[seq[h - 1]]][STATE_TO_IDX[seq[h]]] += 1
            unique_modal[h] = is_free_uniquely_modal(counts)

        earliest = next(
            (
                h
                for h in range(1, max_horizon + 1)
                if all(unique_modal[k] for k in range(h, max_horizon + 1))
            ),
            None,
        )
        self.assertIsNotNone(earliest)
        assert earliest is not None
        self.assertEqual(earliest, 37)
        self.assertFalse(unique_modal[earliest - 1])
        self.assertTrue(all(unique_modal[h] for h in range(earliest, max_horizon + 1)))

        k = 1
        while (1 << (k + 1)) < max_horizon:
            lo, hi = 1 << k, 1 << (k + 1)
            if lo >= earliest:
                pulsed_state = seq[hi]
                free_in_block = sum(
                    1
                    for t in range(lo + 1, hi)
                    if seq[t] == pulsed_state and seq[t + 1] == free_forecast(seq[t])
                )
                self.assertGreater(free_in_block, 1)
                self.assertNotEqual(seq[hi + 1], free_forecast(pulsed_state))
            k += 1

    def test_bijective_update_and_first_two_bit_pulse(self) -> None:
        self.assertEqual(len({free_forecast(s) for s in STATES}), 8)
        self.assertEqual(len({flip_first_two(s) for s in STATES}), 8)
        self.assertEqual(len({flip_first_two(free_forecast(s)) for s in STATES}), 8)
        for s in STATES:
            self.assertEqual(flip_first_two(flip_first_two(s)), s)
            self.assertEqual(flip_first_two(free_forecast(s)), free_forecast(flip_first_two(s)))

        max_horizon = 1024
        seq = generate_triples(max_horizon)
        cur = seq[0]
        for t in range(max_horizon):
            nxt = free_forecast(cur)
            if is_pos_pow2(t):
                nxt = flip_first_two(nxt)
            self.assertEqual(nxt, seq[t + 1])
            cur = nxt


if __name__ == "__main__":
    unittest.main()
