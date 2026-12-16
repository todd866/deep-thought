"""Check the inverse audit against forward scattering and exact boundary cases."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile
import unittest

if __package__:
    from .record_audit import audit
    from .scatter_check import mix, sq
else:
    from record_audit import audit
    from scatter_check import mix, sq


class RecordAuditTests(unittest.TestCase):
    def test_lean_example(self):
        # ScatterExample.interval and .alternatives, in false/true order.
        rows = [[7, -3], ["23/5", "-3/5"]]
        report = audit(rows, "178/3")
        self.assertEqual(report["minimum"], "117/2")
        self.assertEqual(report["next"], {
            "centre": ["89/25", "11/25"], "radius_squared": "8/15",
            "coordinate_radius_squared": "4/15", "signs": ["+", "?"],
        })
        for last, possible in (("11/25", True), ("-1/25", True), ("-1/5", False)):
            full = rows + [[str(4 - F(last)), last]]
            result = audit(full, "178/3")
            self.assertEqual(result["status"] == "possible", possible)
            self.assertEqual(result["first_failure"], None if possible else 2)

    def test_forward_oracle(self):
        # Generate observations using the forward gate. The common mode of
        # each input can be discarded without changing the observed rows.
        for d in range(1, 5):
            zero = (F(),) * d
            # Probe the first coordinate with each unit basis input. The
            # squared row norm gives its maximal squared response per unit cost.
            gains = [mix(zero, tuple(F(i == j) for i in range(d)))[0][0]
                     for j in range(d)]
            for word in product((-1, 1), repeat=d):
                v = tuple(F(3*i - 2, 5) for i in range(d))
                rows, costs = [list(map(str, v))], [sq(v)]
                cells = [(F(11),) * d, tuple(F(x, 7) for x in word),
                         tuple(F(2*x + 3, 11) for x in reversed(word))]
                for u in cells:
                    v, _ = mix(v, u)
                    rows.append(list(map(str, v)))
                    costs.append(costs[-1] + sq(u) - sum(u)**2 / d)
                slack = F(7, 13)
                result = audit(rows, str(costs[-1] + slack))
                self.assertEqual(result["status"], "possible")
                self.assertIsNone(result["first_failure"])
                self.assertEqual(result["mean"], str(sum(v) / d))
                self.assertEqual(result["prefix_minima"], list(map(str, costs)))
                self.assertEqual(result["minimum"], str(costs[-1]))
                forecast = result["next"]
                self.assertEqual(forecast["centre"], list(map(str, mix(v, zero)[0])))
                self.assertEqual(forecast["radius_squared"], str(F(16, 25) * slack))
                self.assertEqual(forecast["coordinate_radius_squared"], str(sq(gains) * slack))

    def test_sign_tangency(self):
        # At total cost 25/8 a zero next row is just attainable.
        tiny = F(1, 10**50)
        for delta, signs in ((-tiny, ["+", "-"]), (F(), ["?", "?"]), (tiny, ["?", "?"])):
            r = audit([[1, -1]], str(F(25, 8) + delta))
            self.assertEqual(r["next"]["centre"], ["3/5", "-3/5"])
            self.assertEqual(r["next"]["signs"], signs)
            extended = audit([[1, -1], [0, 0]], str(F(25, 8) + delta))
            self.assertEqual(extended["minimum"], "25/8")
            self.assertEqual(extended["status"], "over-budget" if delta < 0 else "possible")
        self.assertEqual(audit([[1, -1, 0]], 2)["next"]["signs"], ["+", "-", "0"])
        self.assertEqual(audit([[1, -1, 0]], "17/8")["next"]["signs"], ["+", "-", "?"])
        self.assertEqual(audit([[1, -1, 0]], 3)["next"]["signs"], ["?", "?", "?"])

    def test_scalar_and_no_budget(self):
        result = audit([["-9/6"], ["-3/2"]], "200/2")
        self.assertEqual(result["mean"], "-3/2")
        self.assertEqual(result["budget"], "100")
        self.assertEqual(result["prefix_minima"], ["9/4", "9/4"])
        self.assertEqual(result["next"]["coordinate_radius_squared"], "0")
        self.assertEqual(result["next"]["signs"], ["-"])
        self.assertEqual(audit([[0]], 100)["next"]["signs"], ["0"])
        no_limit = audit([[1, 1], ["3/2", "1/2"]])
        self.assertEqual(no_limit["status"], "possible")
        self.assertEqual(no_limit["minimum"], "89/32")
        self.assertIsNone(no_limit["budget"])
        self.assertIsNone(no_limit["next"])

    def test_failure_order(self):
        rows = [[0, 0], [4, -4], [0, 0]]
        for budget, tick in ((49, 1), (50, 2)):
            r = audit(rows, budget)
            self.assertEqual(r["status"], "over-budget")
            self.assertEqual(r["prefix_minima"], ["0", "50", "68"])
            self.assertEqual(r["minimum"], "68")
            self.assertEqual(r["first_failure"], tick)
            self.assertIsNone(r["next"])
        self.assertEqual(audit([[1, -1]], 0)["first_failure"], 0)
        for budget, tick in ((49, 1), (50, 2), (None, 2)):
            r = audit(rows[:2] + [[2, 1], [0, 0]], budget)
            self.assertEqual(r["status"], "mean-conflict")
            self.assertEqual(r["first_failure"], tick)
            self.assertEqual(r["prefix_minima"], ["0", "50"])
            self.assertIsNone(r["minimum"])
            self.assertIsNone(r["next"])

    def test_invalid_input(self):
        for rows in (None, [], [[]], ["12"], [[1, 2], [2]], [[True]], [[1.0]],
                     [[None]], [["1/0"]], [["nan"]], [[1], [2], [False]]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                audit(rows)
        for budget in (-1, "-1/3", 0.5, True, "1/0", "inf"):
            with self.subTest(budget=budget), self.assertRaises(ValueError):
                audit([[0]], budget)

    def test_cli(self):
        cmd = [sys.executable, "-B", str(Path(__file__).with_name("record_audit.py"))]
        for data, code in (('{"rows":[[0,0]],"budget":0}', 0),
                           ('{"rows":[[1]],"budget":0}', 1),
                           ('{"rows":[[0],[1]]}', 1),
                           ('{"rows":[[1.0]]}', 2), ('{"rows":[[0]],"budegt":2}', 2),
                           ('{"rows":', 2)):
            proc = subprocess.run(cmd, input=data, capture_output=True, text=True, timeout=10)
            self.assertEqual(proc.returncode, code, proc.stderr)
            if code < 2:
                self.assertEqual(json.loads(proc.stdout), audit(**json.loads(data)))
            else:
                self.assertTrue(proc.stderr)
                self.assertNotIn("Traceback", proc.stderr)
        with NamedTemporaryFile("w", suffix=".json") as file:
            json.dump({"rows": [["2/4"]], "budget": "1/4"}, file)
            file.flush()
            proc = subprocess.run(cmd + [file.name], capture_output=True, text=True, timeout=10)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(json.loads(proc.stdout)["minimum"], "1/4")


if __name__ == "__main__":
    unittest.main()
