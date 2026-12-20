"""Path-fibre bijection and adaptive-policy invariance for the n=8 loop sensor."""
from collections import defaultdict
from unittest import TestCase

from atlas.test_slip_loop_sensor import loop_record

N_SITES = 8
ALL_LABELS = tuple(
    (p, hi, lo) for p in (0, 1) for hi in range(4) for lo in (0, 1)
)


def build_table():
    rec = tuple(loop_record(w) for w in range(1 << N_SITES))
    fibres = defaultdict(set)
    for w, label in enumerate(rec):
        fibres[label].add(w)
    return rec, {label: frozenset(words) for label, words in fibres.items()}


def matching_sites(word, target, rec):
    return [site for site in range(N_SITES) if rec[word ^ (1 << site)] == target]


def policy_cycle_current(history):
    p, hi, lo = history[-1]
    return (1 ^ p, (hi + 1) % 4, lo ^ (1 if hi == 3 else 0))


def policy_recent_pair_xor(history):
    p, hi, lo = history[-1]
    _, prev_hi, prev_lo = history[-2] if len(history) >= 2 else (0, 1, 0)
    return (1 ^ p, (hi ^ prev_hi ^ 1) & 3, lo ^ prev_lo ^ (hi & 1))


def policy_recent_triple_mix(history):
    p, hi, lo = history[-1]
    window = history[-3:]
    next_hi = (sum(lbl[1] for lbl in window) + len(history)) % 4
    next_lo = (sum(lbl[2] for lbl in window) ^ (hi & 1)) & 1
    return (1 ^ p, next_hi, next_lo)


def policy_sliding_window_least_seen(history):
    p, hi, lo = history[-1]
    recent = history[-6:]
    candidates = [(1 ^ p, h, l) for h in range(4) for l in (0, 1)]
    return min(
        candidates,
        key=lambda c: (recent.count(c), history.count(c), (c[1] - hi) % 4, c[2] ^ lo),
    )


class SlipPathFibreTest(TestCase):
    def test_fibres_and_legal_label_edges_biject_with_unique_flip_and_inverse(self):
        rec, fibres = build_table()
        self.assertEqual(set(fibres), set(ALL_LABELS))
        self.assertEqual(len(fibres), 16)
        for label in ALL_LABELS:
            self.assertEqual(len(fibres[label]), 16)

        legal_edges = 0
        for src in ALL_LABELS:
            for dst in ALL_LABELS:
                if dst[0] == src[0]:
                    for origin in fibres[src]:
                        self.assertEqual(matching_sites(origin, dst, rec), [])
                    continue

                legal_edges += 1
                forward = {}
                flip_site = {}
                for origin in fibres[src]:
                    sites = matching_sites(origin, dst, rec)
                    self.assertEqual(len(sites), 1)
                    site = sites[0]
                    nxt = origin ^ (1 << site)
                    self.assertEqual((origin ^ nxt).bit_count(), 1)
                    self.assertEqual(rec[nxt], dst)
                    forward[origin] = nxt
                    flip_site[origin] = site

                self.assertEqual(len(set(forward.values())), 16)
                self.assertEqual(set(forward.values()), fibres[dst])

                for origin, nxt in forward.items():
                    rev_sites = matching_sites(nxt, src, rec)
                    self.assertEqual(rev_sites, [flip_site[origin]])
                    self.assertEqual(nxt ^ (1 << rev_sites[0]), origin)

        self.assertEqual(legal_edges, 128)

    def test_deterministic_adaptive_label_policies_have_no_merger_or_elimination(self):
        rec, fibres = build_table()
        policies = (
            policy_cycle_current,
            policy_recent_pair_xor,
            policy_recent_triple_mix,
            policy_sliding_window_least_seen,
        )
        steps = 100

        for policy in policies:
            for start_label in ALL_LABELS:
                history = [start_label]
                states = {origin: origin for origin in fibres[start_label]}
                self.assertEqual(len(states), 16)

                for _ in range(steps):
                    target = policy(history)
                    self.assertIn(target, fibres)
                    self.assertEqual(target[0], 1 ^ history[-1][0])

                    next_states = {}
                    for origin, cur in states.items():
                        sites = matching_sites(cur, target, rec)
                        self.assertEqual(len(sites), 1)
                        nxt = cur ^ (1 << sites[0])
                        self.assertEqual(rec[nxt], target)
                        next_states[origin] = nxt

                    self.assertEqual(len(next_states), 16)
                    self.assertEqual(len(set(next_states.values())), 16)
                    self.assertEqual(set(next_states.values()), fibres[target])

                    states = next_states
                    history.append(target)

                self.assertEqual(len(history), steps + 1)
                self.assertGreater(len(set(history)), 2)

    def test_negative_control_named_physical_site_zero_reveals_information(self):
        rec, fibres = build_table()
        splitting_fibres = {}

        for label in ALL_LABELS:
            buckets = defaultdict(set)
            for origin in fibres[label]:
                buckets[rec[origin ^ 1]].add(origin)
            self.assertEqual(sum(len(ws) for ws in buckets.values()), 16)
            if len(buckets) > 1:
                splitting_fibres[label] = buckets

        self.assertTrue(splitting_fibres)
        self.assertIn((0, 0, 0), splitting_fibres)
        self.assertEqual(len(splitting_fibres), 8)
        for label, buckets in splitting_fibres.items():
            self.assertIn(label[1], (0, 3))
            self.assertEqual(len(buckets), 2)
            for observed, survivors in buckets.items():
                self.assertEqual(observed[0], 1 ^ label[0])
                self.assertEqual(len(survivors), 8)
                self.assertLess(len(survivors), len(fibres[label]))
