"""Independent tests for the finite formation audit."""

from collections import Counter
from random import Random
import unittest

if __package__:
    from .formation_replay import analyze, literal_components, _project_step, physical_tick
else:
    from formation_replay import analyze, literal_components, _project_step, physical_tick


class FormationReplayTests(unittest.TestCase):
    def test_literal_replay_matches_quotient(self):
        for width in (1, 2):
            projected = analyze(width)
            literal = literal_components(width)
            self.assertEqual(literal, projected["first_hit"])

    def test_block_differences_follow_the_physical_tick(self):
        # Define the quotient by permuting lists of bits independently
        # of the integer shifts used in the enumeration.
        rng = Random(811)
        for w in range(1, 5):
            n = 3 * w

            def project(bits):
                return sum((bit ^ bits[j - w]) << j for j, bit in enumerate(bits))

            def row(k):
                return [(k >> j) & 1 for j in range(n)]

            fibres = Counter(project(row(k)) for k in range(1 << n))
            self.assertEqual(set(fibres.values()), {1 << w})
            inputs = [(1 << i, 0) for i in range(n)] + [(0, 1 << i) for i in range(n)]
            inputs += [(rng.randrange(1 << n), rng.randrange(1 << n)) for _ in range(48)]
            for i, j in inputs:
                a, b = row(i), row(j)
                u, v = physical_tick(a + b, n)
                self.assertEqual(_project_step((project(a), project(b)), n),
                                 (project(u), project(v)))

    def test_odd_width_control_is_computed(self):
        result = analyze(3)
        self.assertEqual(result["total_starts"], 1 << 18)
        self.assertEqual(result["projected_states"], 1 << 12)
        self.assertEqual(result["ever_hitting"], 254080)
        self.assertEqual(result["global_event_period"], 63)

    def test_exact_hit_counts_and_global_periods(self):
        expected = {
            1: (64, 64, 5),
            2: (2176, 1 << 12, 10),
            4: (1263616, 1 << 24, 20),
        }
        for width, (hits, total, period) in expected.items():
            result = analyze(width)
            self.assertEqual(result["ever_hitting"], hits)
            self.assertEqual(result["total_starts"], total)
            self.assertEqual(result["global_event_period"], period)

    def test_width_four_exact_lumping(self):
        result = analyze(4)
        self.assertEqual(result["total_starts"], 1 << 24)
        self.assertEqual(result["projected_states"], 1 << 16)
        self.assertEqual(result["never_hitting"], 15513600)
        self.assertEqual(result["visit_period"][(1, 0)], result["never_hitting"])

    def test_histograms_partition_all_starts(self):
        for width in range(1, 5):
            result = analyze(width)
            self.assertEqual(result["always_in_event"], 1 << (2 * width))
            self.assertEqual(result["first_hit"][0], 1 << (4 * width))
            self.assertEqual(result["visit_period"][(1, 1)], result["always_in_event"])
            first = sum(result["first_hit"].values())
            self.assertEqual(first, result["ever_hitting"])
            visits = sum(result["visit_period"].values())
            self.assertEqual(visits, result["total_starts"])


if __name__ == "__main__":
    unittest.main()
