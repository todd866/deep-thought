"""Named-site probe separation and 256-mask class invariance for the n=8 loop sensor."""
from collections import defaultdict
from unittest import TestCase

from atlas.test_slip_loop_sensor import loop_record

N_SITES = 8
ALL_LABELS = tuple(
    (p, hi, lo) for p in (0, 1) for hi in range(4) for lo in (0, 1)
)


def sites_67_parity(word):
    return ((word >> 6) & 1) ^ ((word >> 7) & 1)


def probe_site(label):
    parity, hi, _ = label
    if hi in (0, 3):
        return 0
    if parity == (hi & 1):
        return 2
    return 4


def build_fibres():
    rec = tuple(loop_record(w) for w in range(1 << N_SITES))
    fibres = defaultdict(set)
    for w, label in enumerate(rec):
        fibres[label].add(w)
    return rec, {label: frozenset(words) for label, words in fibres.items()}


class SlipNamedProbeTest(TestCase):
    def test_chosen_probe_splits_every_label_into_two_sites_67_parity_classes(self):
        rec, fibres = build_fibres()
        self.assertEqual(set(fibres), set(ALL_LABELS))
        self.assertEqual(len(fibres), 16)
        site_counts = defaultdict(int)

        for label in ALL_LABELS:
            fibre = fibres[label]
            self.assertEqual(len(fibre), 16)

            class_0 = frozenset(w for w in fibre if sites_67_parity(w) == 0)
            class_1 = frozenset(w for w in fibre if sites_67_parity(w) == 1)
            self.assertEqual(len(class_0), 8)
            self.assertEqual(len(class_1), 8)
            self.assertTrue(class_0.isdisjoint(class_1))
            self.assertEqual(class_0 | class_1, fibre)

            site = probe_site(label)
            self.assertIn(site, (0, 2, 4))
            site_counts[site] += 1
            mask = 1 << site

            out_0 = {rec[w ^ mask] for w in class_0}
            out_1 = {rec[w ^ mask] for w in class_1}
            self.assertEqual(len(out_0), 1)
            self.assertEqual(len(out_1), 1)
            r0 = next(iter(out_0))
            r1 = next(iter(out_1))
            self.assertNotEqual(r0, r1)
            self.assertEqual(r0[0], 1 ^ label[0])
            self.assertEqual(r1[0], 1 ^ label[0])
            self.assertEqual(r0[1], label[1] ^ (site // 2))
            self.assertEqual(r1[1], label[1] ^ (site // 2))
            self.assertNotEqual(r0[2], r1[2])

            buckets = defaultdict(set)
            for w in fibre:
                buckets[rec[w ^ mask]].add(w)
            self.assertEqual(buckets, {r0: set(class_0), r1: set(class_1)})

        self.assertEqual(dict(site_counts), {0: 8, 2: 4, 4: 4})

    def test_all_256_masks_give_identical_readout_within_each_class(self):
        rec, fibres = build_fibres()

        for label in ALL_LABELS:
            fibre = fibres[label]
            class_0 = tuple(sorted(w for w in fibre if sites_67_parity(w) == 0))
            class_1 = tuple(sorted(w for w in fibre if sites_67_parity(w) == 1))
            self.assertEqual(len(class_0), 8)
            self.assertEqual(len(class_1), 8)

            profile_0 = tuple(rec[class_0[0] ^ mask] for mask in range(1 << N_SITES))
            profile_1 = tuple(rec[class_1[0] ^ mask] for mask in range(1 << N_SITES))
            self.assertNotEqual(profile_0, profile_1)

            for mask in range(1 << N_SITES):
                readouts_0 = {rec[w ^ mask] for w in class_0}
                readouts_1 = {rec[w ^ mask] for w in class_1}
                self.assertEqual(len(readouts_0), 1)
                self.assertEqual(len(readouts_1), 1)
                self.assertEqual(next(iter(readouts_0)), profile_0[mask])
                self.assertEqual(next(iter(readouts_1)), profile_1[mask])

            chosen_mask = 1 << probe_site(label)
            self.assertNotEqual(profile_0[chosen_mask], profile_1[chosen_mask])

    def test_period_4_and_period_8_example_0_vs_86_separated_by_named_probe(self):
        rec, _ = build_fibres()
        short_cycle = (0, 1, 5, 4, 0, 1, 5, 4, 0)
        long_cycle = (86, 84, 80, 81, 89, 91, 95, 94, 86)

        for cycle in (short_cycle, long_cycle):
            for a, b in zip(cycle, cycle[1:]):
                self.assertEqual((a ^ b).bit_count(), 1)

        self.assertEqual(
            tuple(rec[w] for w in short_cycle),
            tuple(rec[w] for w in long_cycle),
        )
        self.assertEqual(short_cycle[0], 0)
        self.assertEqual(short_cycle[4], 0)
        self.assertNotIn(0, short_cycle[1:4])
        self.assertEqual(long_cycle[0], 86)
        self.assertEqual(long_cycle[4], 89)
        self.assertEqual((long_cycle[0] ^ long_cycle[4]).bit_count(), 4)
        self.assertNotIn(86, long_cycle[1:8])
        self.assertEqual(long_cycle[8], 86)

        self.assertEqual(rec[0], (0, 0, 0))
        self.assertEqual(rec[86], (0, 0, 0))
        self.assertEqual(sites_67_parity(0), 0)
        self.assertEqual(sites_67_parity(86), 1)

        site = probe_site(rec[0])
        self.assertEqual(site, 0)
        self.assertEqual(rec[0 ^ (1 << site)], (1, 0, 0))
        self.assertEqual(rec[86 ^ (1 << site)], (1, 0, 1))
        self.assertNotEqual(rec[0 ^ (1 << site)], rec[86 ^ (1 << site)])

        for u, v in zip(short_cycle, long_cycle):
            self.assertEqual(rec[u], rec[v])
            self.assertNotEqual(sites_67_parity(u), sites_67_parity(v))
            step_site = probe_site(rec[u])
            self.assertNotEqual(rec[u ^ (1 << step_site)], rec[v ^ (1 << step_site)])
