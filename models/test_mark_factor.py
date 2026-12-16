"""Independent finite checks of the permutation factor and collision witnesses."""
import itertools
import json
import math
from pathlib import Path
import subprocess
import sys
import unittest

if __package__:
    from .mark_audit import audit
else:
    from mark_audit import audit


def oracle(step, edges):
    """Backwards breadth-first search on ordered pairs, from the diagonal."""
    n = len(step)
    parents = [{i} for i in range(n)]
    for i, j in edges:
        parents[i].add(j)
        parents[j].add(i)
    inverse = {y: x for x, y in enumerate(step)}
    layer = {(x, x) for x in range(n)}
    first = {pair: 0 for pair in layer}
    tick = 0
    while layer:
        tick += 1
        layer = {(inverse[x], inverse[y]) for a, b in layer
                 for x in parents[a] for y in parents[b]} - first.keys()
        first.update(dict.fromkeys(layer, tick))
    return first, parents


class MarkFactorTests(unittest.TestCase):
    def test_all_up_to_four(self):
        checked = 0
        for n in range(1, 5):
            pairs = list(itertools.combinations(range(n), 2))
            for bits in range(1 << len(pairs)):
                edges = [list(e) for i, e in enumerate(pairs) if bits >> i & 1]
                for step in itertools.permutations(range(n)):
                    data = {"step": list(step), "edges": edges}
                    first, near = oracle(step, edges)
                    report = audit(data)
                    labels, p = report["labels"], report["label_step"]
                    self.assertEqual(sorted(p), list(range(report["capacity"])))
                    for i in range(n):
                        self.assertEqual(p[labels[i]], labels[step[i]])
                    for i, j in edges:
                        self.assertEqual(labels[i], labels[j])
                    for i, j in pairs:
                        self.assertEqual(labels[i] == labels[j], (i, j) in first)
                        hit = audit(dict(data, pair=[i, j]))
                        if (i, j) not in first:
                            self.assertEqual(hit["status"], "protected")
                            self.assertNotIn("tick", hit)
                            continue
                        self.assertEqual(hit["tick"], first[i, j])
                        left, right = hit["paths"]
                        self.assertEqual(left[-1], right[-1])
                        for x, path in ((i, left), (j, right)):
                            self.assertEqual(path[0], x)
                            self.assertEqual(len(path), first[i, j]+1)
                            for a, b in zip(path, path[1:]):
                                self.assertIn(b, near[step[a]])
                    checked += 1
        self.assertEqual(checked, 1589)

    def test_same_edges_different_dynamics(self):
        data = {"edges": [[0, 1], [2, 3]], "pair": [0, 2]}
        collapsed = audit(dict(data, step=[0, 2, 3, 1]))
        self.assertEqual((collapsed["capacity"], collapsed["tick"]), (1, 2))
        flipped = audit(dict(data, step=[2, 3, 0, 1]))
        # Both trajectories visit state 0, but never at the same tick.
        self.assertEqual(flipped["label_step"], [1, 0])
        self.assertEqual(flipped["status"], "protected")

    def test_same_start_and_redundant_edges(self):
        report = audit({"step": [0], "edges": [[0, 0], [0, 0]], "pair": [0, 0]})
        self.assertEqual(report["tick"], 0)
        self.assertEqual(report["paths"], [[0], [0]])

    def test_invalid(self):
        for bad in ({"step": []}, {"step": [0, 0]}, {"step": [False]}, {"pair": None},
                    {"edges": [[0, 1]]}, {"pair": [0, -1]}, {"edges": [None]}, {"typo": 1}):
            with self.assertRaises(ValueError):
                audit(dict({"step": [0], "edges": []}, **bad))

    def test_cli(self):
        cli = Path(__file__).with_name("mark_audit.py")
        data = {"edges": [[0, 1], [2, 3]], "pair": [0, 2]}
        for step, code in (([2, 3, 0, 1], 0), ([0, 2, 3, 1], 1), ([1, 0], 2)):
            payload = dict(data, step=step)
            p = subprocess.run([sys.executable, "-B", str(cli)], text=True, capture_output=True,
                               input=json.dumps(payload), check=False)
            self.assertEqual(p.returncode, code)
            if code != 2:
                self.assertEqual(json.loads(p.stdout), audit(payload))

    def test_proof_export(self):
        cli = Path(__file__).with_name("mark_audit.py")
        for step, statement in (([2, 3, 0, 1], "Permanent"), ([0, 2, 3, 1], "¬ Permanent")):
            data = {"step": step, "edges": [[0, 1], [2, 3]], "pair": [0, 2]}
            p = subprocess.run([sys.executable, "-B", str(cli), "--lean"], text=True,
                               input=json.dumps(data), capture_output=True, check=True)
            self.assertIn(f"theorem verdict : {statement} edge step 0 2", p.stdout)
            self.assertIn("#print axioms verdict", p.stdout)
        for data in ({"step": [0], "edges": []},
                     {"step": [0], "edges": [], "pair": [0, "untrusted"]}):
            p = subprocess.run([sys.executable, "-B", str(cli), "--lean"], text=True,
                               input=json.dumps(data), capture_output=True, check=False)
            self.assertEqual(p.returncode, 2)
            self.assertEqual(p.stdout, "")


class IntervalTests(unittest.TestCase):
    def test_exact_reachable_intervals(self):
        # The storage map is increasing. The lower end for the positive
        # mark follows sqrt(x)-r until the two reachable intervals meet.
        for r in (0.2, 0.25, 0.251, 0.26, 0.4, 1):
            x = 0.5
            limit = math.ceil(1/(r-0.25))+1 if r > 0.25 else 1000
            for _ in range(limit):
                x = math.sqrt(x)-r
                if x <= 0:
                    break
            if r > 0.25:
                self.assertLessEqual(x, 0)
            else:
                self.assertGreaterEqual(x, 0.25)


if __name__ == "__main__":
    unittest.main()
