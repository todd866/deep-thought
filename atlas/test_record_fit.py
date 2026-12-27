import unittest
from itertools import permutations, product

from atlas.record_fit import assignment, compile_rows, reset_rows


def exhaustive(rows, clock_through):
    """Search physical permutations directly. Seeds are states 0..n-1."""
    n, width = len(rows), len(rows[0])
    for size in range(n, n*width+1):
        for tick in permutations(range(size)):
            readings, ages = {}, {}
            consistent = True
            for seed, row in enumerate(rows):
                q = seed
                for i, y in enumerate(row):
                    if (readings.setdefault(q, y) != y or
                            (i <= clock_through and ages.setdefault(q, i) != i)):
                        consistent = False
                        break
                    q = tick[q]
                if not consistent:
                    break
            if consistent:
                return size
    raise AssertionError("failed even with separate cycles")


class RecordFitTests(unittest.TestCase):
    def check(self, rows, age=0):
        m = compile_rows(rows, clock_through=age)
        self.assertEqual(sorted(m.step), list(range(len(m.read))))
        self.assertEqual(sorted(m.link), list(range(len(rows))))
        self.assertEqual(len(set(m.start)), len(rows))
        for i, row in enumerate(rows):
            self.assertEqual(tuple(m.trace(i, len(row))), row)
        return m

    def test_all_binary_pairs_of_three_samples(self):
        # Includes identical rows with distinct preparations and clips
        # that cross several boundaries before the final reading.
        for rows in product(product(range(2), repeat=3), repeat=2):
            for age in range(3):
                m = self.check(rows, age)
                self.assertEqual(len(m.step), exhaustive(rows, age))

    def test_assignment_against_all_routings(self):
        for entries in product((1, 3), repeat=9):
            matrix = [entries[i:i+3] for i in range(0, 9, 3)]

            def cost(p):
                return sum(matrix[i][j] for i, j in enumerate(p))

            self.assertEqual(cost(assignment(matrix)), min(map(cost, permutations(range(3)))))

    def test_reset_law_and_clock(self):
        for n in range(1, 5):
            for outputs in product(range(n), repeat=n):
                d = n-len(set(outputs))
                for z in range(n):
                    for h in (0, 1, 3):
                        rows = reset_rows(outputs, h, z)
                        full = n*(h+1)+d
                        for age in {0, h}:
                            m = self.check(rows, age)
                            saving = h if age == 0 and z in outputs else 0
                            self.assertEqual(len(m.step), full-saving)
                            # Check clock availability from visited states,
                            # with no reference to the assignment certificate.
                            visits = set()
                            for q in m.start:
                                for _ in range(h+1):
                                    visits.add(q)
                                    q = m.step[q]
                            self.assertEqual(len(visits) == n*(h+1), saving == 0)

    def test_one_spare_can_hide_one_answer(self):
        for d in range(8):
            outputs = (0,)*(d+1) + tuple(range(d+1, 8))
            m = self.check(reset_rows(outputs, 100))
            self.assertEqual(len(m.step), 708+d)
        finish = (1, 1, 2, 3, 4, 5, 6, 7)
        self.assertEqual(len(self.check(reset_rows(finish, 100)).step), 809)
        self.assertEqual(len(self.check(reset_rows((1,)*8, 100)).step), 815)

    def test_validation(self):
        for bad in ((), ((),), ((1,), (2, 3))):
            with self.assertRaises(ValueError):
                compile_rows(bad)
        for bad in (-1, 2, True):
            with self.assertRaises(ValueError):
                compile_rows(((1, 2),), clock_through=bad)
        with self.assertRaises(ValueError):
            reset_rows((0, 2), 1)
