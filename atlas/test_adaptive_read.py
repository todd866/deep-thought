"""Exact Fraction checks for adaptive one-cut gain read on unclocked memory."""
from fractions import Fraction
import unittest

from atlas.adaptive_read import EDGES, LOW, recover
from atlas.test_unclocked_memory import interval, SUFFIXES
from atlas.test_gain_sensor import possible_bins, RS


def bin_envelopes():
    by_bin = {b: [n for n in range(11, 37) if b in possible_bins(RS[n])] for b in range(6)}
    return {
        b: {s: (min(interval(n, s)[0] for n in ages), max(interval(n, s)[1] for n in ages)) for s in SUFFIXES}
        for b, ages in by_bin.items()
    }


def separating_cuts(b0, b1):
    return [k for k in range(1, 6) if max(b0) < k <= min(b1) or max(b1) < k <= min(b0)]


class AdaptiveReadTest(unittest.TestCase):
    def test_callback_on_every_decision_region(self):
        envs = bin_envelopes()
        breaks = {v/27 for row in LOW for v in row}
        breaks.update(x for env in envs.values() for pair in env.values() for x in pair)
        cuts = set()
        for i, env in envs.items():
            g = -1 if i == 0 else EDGES[i-1]
            for suffix, (lo, hi) in env.items():
                points = sorted(p for p in breaks if lo <= p <= hi)
                for z in points + [(a+b)/2 for a,b in zip(points,points[1:])]:
                    calls = []
                    def below(threshold):
                        calls.append(threshold)
                        return g < threshold
                    self.assertEqual(recover(z, -z, below), suffix)
                    self.assertLessEqual(len(calls), 1)
                    cuts.update(calls)
        self.assertEqual(cuts, set(EDGES))

    def test_single_adaptive_cut_and_five_cut_necessity(self):
        envs = bin_envelopes()
        pts = sorted({x for b in range(6) for s in SUFFIXES for x in envs[b][s]})
        mids = [(a + b) / 2 for a, b in zip(pts, pts[1:])]
        self.assertEqual((len(pts), len(mids)), (96, 95))
        self.assertTrue(all(isinstance(z, Fraction) for z in pts + mids))

        ambiguous, pairs, orientations = 0, set(), set()
        forced_all, forced_mid = set(), set()
        for is_mid, z in [(False, p) for p in pts] + [(True, m) for m in mids]:
            hits = {}
            for b in range(6):
                matched = [s for s in SUFFIXES if envs[b][s][0] <= z <= envs[b][s][1]]
                self.assertLessEqual(len(matched), 1)
                if matched:
                    hits[b] = matched[0]
            sufs = sorted(set(hits.values()))
            self.assertLessEqual(len(sufs), 2)
            if len(sufs) == 2:
                ambiguous += 1
                s0, s1 = sufs
                self.assertNotEqual(s0[0], s1[0])
                pairs.add((s0, s1))
                b0 = [b for b, s in hits.items() if s == s0]
                b1 = [b for b, s in hits.items() if s == s1]
                cuts = separating_cuts(b0, b1)
                self.assertTrue(cuts, f"no single cut for {s0}:{b0} vs {s1}:{b1}")
                orientations.add("lo0" if max(b0) < min(b1) else "lo1")
                if len(cuts) == 1:
                    forced_all.add(cuts[0])
                    if is_mid:
                        forced_mid.add(cuts[0])

        self.assertEqual(ambiguous, 90)
        self.assertEqual(orientations, {"lo0", "lo1"})
        self.assertEqual(pairs, {
            ((0, 0, 0), (1, 0, 0)), ((0, 0, 1), (1, 0, 1)), ((0, 1, 0), (1, 1, 0)),
            ((0, 1, 1), (1, 0, 1)), ((0, 1, 1), (1, 1, 1)),
        })
        self.assertEqual(forced_all, {1, 2, 3, 4, 5})
        self.assertEqual(forced_mid, {1, 2, 3, 4, 5})


if __name__ == "__main__":
    unittest.main()
