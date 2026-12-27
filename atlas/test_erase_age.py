import unittest
from itertools import permutations, product
from math import factorial, prod

from atlas.erase_age import probe, reconstruct
from atlas.goal_hold import build


def observe(f, h, step):
    """Infer a labelling from the prescribed prefix, without using build."""
    labels = [None]*len(step)
    for x in range(len(f)):
        state = value = x
        for _ in range(h+1):
            if labels[state] is not None and labels[state] != value:
                return None
            labels[state] = value
            state, value = step[state], f[value]
    if None in labels:
        raise AssertionError("an optimal machine has an inaccessible state")
    return labels


class EraseAgeTests(unittest.TestCase):
    def test_exhaustive_hidden_permutations(self):
        # Fix the seed names, leaving all hidden permutations unconstrained.
        for n, h in ((2, 1), (2, 4), (3, 1), (3, 2), (4, 1)):
            for f in product(range(n), repeat=n):
                r = n-len(set(f))
                size = n+h*r
                rows = set()
                solutions = 0
                for step in permutations(range(size)):
                    labels = observe(f, h, step)
                    if labels is None:
                        continue
                    solutions += 1
                    end = list(range(n))
                    for _ in range(h+1):
                        end = [step[q] for q in end]
                    row = tuple(labels[q] for q in end)
                    rows.add(row)
                    rebuilt = reconstruct(f, h, row)
                    # Build a conjugacy by following the two permutations.
                    rename = dict(enumerate(range(n)))
                    queue = list(range(n))
                    for s in queue:
                        t = rename[s]
                        self.assertEqual(labels[s], rebuilt.labels[t])
                        if step[s] not in rename:
                            rename[step[s]] = rebuilt.permutation[t]
                            queue.append(step[s])
                        self.assertEqual(rename[step[s]], rebuilt.permutation[t])
                    self.assertEqual(set(rename.values()), set(range(size)))
                self.assertEqual(len(rows), factorial(r)*prod(f.count(y) for y in set(f)))
                self.assertEqual(solutions, len(rows)*factorial(size-n))

    def test_all_reset_permutations(self):
        for n in range(1, 7):
            for g in permutations(range(n)):
                machine = reconstruct((0,)*n, 4, g)
                self.assertEqual(probe(machine), g)
                for x in range(n):
                    self.assertEqual(machine.run(x, 4), (0,)*4)

    def test_one_spare_state_delays_identification(self):
        # Five states instead of four for a binary reset through step two.
        a, b = (build((0, 0), 3, routing=g) for g in ((0, 1), (1, 0)))
        for x in range(2):
            self.assertEqual(a.run(x, 3), b.run(x, 3))
            self.assertNotEqual(a.run(x, 4), b.run(x, 4))
        self.assertEqual(a.permutation[0], 0)
        self.assertTrue(all(i != j for i, j in enumerate(b.permutation)))

    def test_invalid_readings_and_routes(self):
        # An ordinary return must show the correct next iterate, even
        # when the decoded routing alone would be a valid permutation.
        for f, h, row in (((0, 1), 1, (1, 0)), ((0, 0), 1, (0, 0)),
                          ((0, 0), 1, (0, 2)), ((0, 0), 0, (0, 1)),
                          ((0, 0), 1, (1,)), ((0, 0), 1, (False, 1))):
            with self.assertRaises(ValueError):
                reconstruct(f, h, row)
        with self.assertRaises(ValueError):
            build((0, 1), 3, routing=(1, 0))
