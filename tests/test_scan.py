"""Regression checks for duplicate equation lemmas in imported Lean modules."""
import unittest

from scan import parse_log


class ImportTests(unittest.TestCase):
    def test_shared_equation_lemma(self):
        result = 'DT {"decl":"shared.eq_1","status":"unknown"}\n'
        rows, duplicates = parse_log("MODULE A\n"+result+"MODULE B\n"+result, ["A","B"])
        self.assertEqual(rows, [dict(decl="shared.eq_1", status="unknown", module="A")])
        self.assertEqual(duplicates, {"shared.eq_1":["B"]})

    def test_reject_incomplete_import(self):
        with self.assertRaises(ValueError):
            parse_log("MODULE A\n", ["A","B"])

    def test_reject_disagreement(self):
        line = 'DT {"decl":"shared.eq_1","status":"unknown"}\n'
        with self.assertRaises(ValueError):
            parse_log("MODULE A\n"+line+"MODULE B\n"+line.replace("unknown","empty"), ["A","B"])
