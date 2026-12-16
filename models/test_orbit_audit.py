"""Independent tests for the orbit hypergraph auditor."""
import itertools
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

if __package__:
    from . import orbit_audit
else:
    import orbit_audit


def brute_colouring(n, edges):
    for bits in itertools.product((0, 1), repeat=n):
        if all(len({bits[v] for v in edge}) == 2 for edge in edges):
            return list(bits)
    return None


def all_nonempty_edges(n):
    return [tuple(i for i in range(n) if mask >> i & 1)
            for mask in range(1, 1 << n)]


class OrbitAuditTests(unittest.TestCase):
    def test_exhaustive_incidence_on_three_components(self):
        edges = all_nonempty_edges(3)
        for mask in range(1 << len(edges)):
            family = [list(edge) for i, edge in enumerate(edges) if mask >> i & 1]
            report = orbit_audit.audit({"components": 3, "orbits": family})
            expected = brute_colouring(3, family)
            if expected is None:
                self.assertEqual(report["status"], "forced", family)
                witness = report["minimal_conflict"]
                self.assertEqual(brute_colouring(3, [family[i] for i in witness]), None)
                for j in range(len(witness)):
                    reduced = [family[i] for k, i in enumerate(witness) if k != j]
                    self.assertIsNotNone(brute_colouring(3, reduced))
            else:
                self.assertEqual(report["status"], "avoidable", family)
                colouring = report["coloring"]
                self.assertEqual(len(colouring), 3)
                self.assertTrue(all(len({colouring[v] for v in edge}) == 2
                                    for edge in family))

    def test_graph_and_fano_examples(self):
        triangle = {"components": 3, "orbits": [[0, 1], [1, 2], [2, 0]]}
        self.assertEqual(orbit_audit.audit(triangle),
                         {"status": "forced", "minimal_conflict": [0, 1, 2]})
        square = {"components": 4, "orbits": [[0, 1], [1, 2], [2, 3], [3, 0]]}
        self.assertEqual(orbit_audit.audit(square)["status"], "avoidable")
        fano = [[0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6],
                [4, 5, 0], [5, 6, 1], [6, 0, 2]]
        report = orbit_audit.audit({"components": 7, "orbits": fano})
        self.assertEqual(report["status"], "forced")
        self.assertEqual(report["minimal_conflict"], list(range(7)))

    def test_malformed_and_resource_statuses(self):
        bad = ({"components": True, "orbits": []},
               {"components": 2, "orbits": [[]]},
               {"components": 2, "orbits": [[0, 2]]},
               {"components": 2, "orbits": [[False, 1]]},
               {"components": 2, "orbits": [], "extra": 1})
        for data in bad:
            with self.assertRaises(ValueError):
                orbit_audit.audit(data)
        report = orbit_audit.audit({"components": orbit_audit.MAX_COMPONENTS + 1,
                                    "orbits": []})
        self.assertEqual(report["status"], "unresolved")

    def test_limits_return_no_verdict(self):
        big = {"components": 2, "orbits": [[0, 1]] * (orbit_audit.MAX_ORBITS + 1)}
        self.assertEqual(orbit_audit.audit(big)["status"], "unresolved")
        with patch.object(orbit_audit, "_Budget", return_value=orbit_audit._Budget(0)):
            data = {"components": 3, "orbits": [[0, 1, 2]]}
            self.assertEqual(orbit_audit.audit(data)["status"], "unresolved")

    def test_cli_exit_and_json_contract(self):
        cli = Path(__file__).with_name("orbit_audit.py")
        cases = (({"components": 3, "orbits": [[0, 1], [1, 2], [2, 0]]}, 0, "forced"),
                 ({"components": 2, "orbits": [[0, 1]]}, 1, "avoidable"),
                 ({"components": 257, "orbits": []}, 2, "unresolved"),
                 ({"components": 2, "orbits": [[]]}, 3, "malformed"))
        for data, code, status in cases:
            proc = subprocess.run([sys.executable, "-B", str(cli)], input=json.dumps(data),
                                  text=True, capture_output=True, check=False)
            self.assertEqual(proc.returncode, code, proc.stderr)
            self.assertEqual(json.loads(proc.stdout)["status"], status)


if __name__ == "__main__":
    unittest.main()
