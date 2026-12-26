import itertools
import unittest


def has_fold(vals):
    n = len(vals)
    return any(vals[(i - 1) % n] == vals[(i + 1) % n] for i in range(n))


def is_valid_assignment(vals, p, *, allow_folds=False):
    n = len(vals)
    if n < 3 or p < 3:
        return False
    for i, v in enumerate(vals):
        if not (0 <= v < p):
            return False
        if (vals[(i + 1) % n] - v) % p not in (1, p - 1):
            return False
        if not allow_folds and vals[(i - 1) % n] == vals[(i + 1) % n]:
            return False
    return True


def enumerate_ring_assignments(n, p, *, anchor=None, allow_folds=False):
    """Brute DFS enumeration of Z/pZ assignments on an unoriented n-ring."""
    if n < 3 or p < 3:
        raise ValueError("n and p must be at least 3")
    starts = (anchor % p,) if anchor is not None else range(p)
    results = []
    path = [0] * n

    def dfs(idx):
        if idx == n:
            if (path[0] - path[n - 1]) % p not in (1, p - 1):
                return
            if not allow_folds and (path[n - 2] == path[0] or path[n - 1] == path[1]):
                return
            results.append(tuple(path))
            return
        prev = path[idx - 1]
        for step in (-1, 1):
            nxt = (prev + step) % p
            if not allow_folds and idx >= 2 and nxt == path[idx - 2]:
                continue
            path[idx] = nxt
            dfs(idx + 1)

    for start in starts:
        path[0] = start
        dfs(1)
    return results


class RingAssignmentTests(unittest.TestCase):
    def test_no_backtracking_grid(self):
        for p in range(3, 9):
            for n in range(3, 13):
                with self.subTest(p=p, n=n):
                    all_sols = enumerate_ring_assignments(n, p, allow_folds=False)
                    anchored = enumerate_ring_assignments(n, p, anchor=0, allow_folds=False)
                    self.assertEqual(len(all_sols), len(set(all_sols)))
                    self.assertEqual(len(anchored), len(set(anchored)))
                    for a in all_sols:
                        self.assertTrue(is_valid_assignment(a, p, allow_folds=False))
                    self.assertEqual(anchored, [a for a in all_sols if a[0] == 0])

                    compatible = n % p == 0
                    self.assertEqual(len(all_sols), 2 * p if compatible else 0)
                    self.assertEqual(len(anchored), 2 if compatible else 0)
                    if compatible:
                        a0, a1 = anchored
                        self.assertNotEqual(a0, a1)
                        self.assertEqual(a1, tuple((-v) % p for v in a0))

    def test_negative_control_folds_n4_p6(self):
        self.assertEqual(enumerate_ring_assignments(4, 6, allow_folds=False), [])
        self.assertEqual(enumerate_ring_assignments(4, 6, anchor=0, allow_folds=False), [])

        folded = enumerate_ring_assignments(4, 6, allow_folds=True)
        folded_anchored = enumerate_ring_assignments(4, 6, anchor=0, allow_folds=True)
        self.assertEqual(len(folded), 36)
        self.assertEqual(len(set(folded)), 36)
        self.assertEqual(len(folded_anchored), 6)
        self.assertEqual(folded_anchored, [a for a in folded if a[0] == 0])
        for a in folded:
            self.assertTrue(is_valid_assignment(a, 6, allow_folds=True))
            self.assertFalse(is_valid_assignment(a, 6, allow_folds=False))
            self.assertTrue(has_fold(a))

        exhaustive = {
            a
            for a in itertools.product(range(6), repeat=4)
            if is_valid_assignment(a, 6, allow_folds=True)
        }
        self.assertEqual(set(folded), exhaustive)

    def test_negative_control_other_incompatible_folds(self):
        self.assertEqual(enumerate_ring_assignments(5, 3, allow_folds=False), [])
        folded_5_3 = enumerate_ring_assignments(5, 3, allow_folds=True)
        self.assertEqual(len(folded_5_3), 30)
        self.assertTrue(all(has_fold(a) for a in folded_5_3))
        self.assertEqual(enumerate_ring_assignments(3, 4, allow_folds=True), [])

    def test_dfs_matches_cartesian_product_small(self):
        for n, p in ((3, 3), (3, 4), (4, 4), (4, 6), (5, 3), (5, 5)):
            for allow_folds in (False, True):
                with self.subTest(n=n, p=p, allow_folds=allow_folds):
                    dfs_sols = enumerate_ring_assignments(n, p, allow_folds=allow_folds)
                    brute_sols = {
                        a
                        for a in itertools.product(range(p), repeat=n)
                        if is_valid_assignment(a, p, allow_folds=allow_folds)
                    }
                    self.assertEqual(len(dfs_sols), len(set(dfs_sols)))
                    self.assertEqual(set(dfs_sols), brute_sols)


    def test_from_undirected_controller_edges(self):
        # Forget which way each arrow pointed before searching.
        from collections import defaultdict
        from math import gcd
        for n in range(2, 14):
            for z in range(1, n):
                adj = defaultdict(set)
                for x, bit in itertools.product(range(n), (0, 1)):
                    y = (x + bit*z) % n
                    target = y, bit ^ (y == 0)
                    adj[x, bit].add(target)
                    adj[target].add((x, bit))
                root = (0, 1)
                self.assertEqual(len(adj[root]), 2)
                p = n // gcd(n, z) + 1
                for first in adj[root]:
                    path = [root, first]
                    while path[-1] != root:
                        options = adj[path[-1]] - {path[-2]}
                        self.assertEqual(len(options), 1)
                        path.append(options.pop())
                        self.assertLessEqual(len(path), 2*n+1)
                    self.assertEqual(len(path)-1, p)
                    self.assertEqual(set(path[1:-1]) & {root}, set())
                    self.assertEqual(sum(bit == 0 for _, bit in path[:-1]), 1)
                self.assertEqual(adj[z, 0], {(z, 0)})


    def test_phase_only_memories(self):
        for n in range(2, 30):
            for z in range(1, n):
                def advance(s):
                    x, bit = s
                    y = (x + bit*z) % n
                    return y, bit ^ (y == 0)
                table = {(x, b): advance((x, b)) for x in range(n) for b in (0, 1)}
                inverse = {y: x for x, y in table.items()}
                pairs = set()
                for f in (table, inverse):
                    for b in (0, 1):
                        t = f[(0, b)]
                        pairs.add((t[0], f[t][0]))
                self.assertEqual(len(pairs), 2 if (2*z) % n == 0 else 4)
                self.assertEqual(len({p[0] for p in pairs}), 2 if (2*z) % n == 0 else 3)


if __name__ == "__main__":
    unittest.main()
