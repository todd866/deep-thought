import unittest

def build_controller(p, reports, n):
    subs = [sorted(set(r)) for r in reports]
    k = max(len(s) for s in subs)
    states = [(r, c) for r in range(p) for c in range(k**n)]
    writes = [{(r, c): (x if r == 0 else 0 if r == x else r, c) for r, c in states} for x in range(p)]
    rperms = []
    for sub in subs:
        m = {(x, c): (0, c * k + i) for c in range(k**n // k) for i, x in enumerate(sub)}
        used = set(m.values())
        m.update(zip([s for s in states if s not in m], [s for s in states if s not in used]))
        rperms.append(m)
    return k, states, writes, rperms

class TestReversibleCueController(unittest.TestCase):
    def check_case(self, p, reports, n):
        k, states, writes, rperms = build_controller(p, reports, n)
        self.assertEqual(len(states), p * k**n)
        for perm in writes + rperms:
            self.assertEqual(sorted(perm), states)
            self.assertEqual(sorted(perm.values()), states)
        self.assertTrue(all(w[w[s]] == s for w in writes for s in states))
        for rep, perm in zip(reports, rperms):
            for c in range(k**n // k):
                for rank, pidx in enumerate(sorted(set(rep))):
                    self.assertEqual(perm[(pidx, c)], (0, c * k + rank))
        reach = {(0, 0)}
        for t in range(n + 1):
            self.assertEqual(reach, {(0, c) for c in range(k**t)})
            self.assertTrue(all(writes[x][s][0] == x for s in reach for x in range(p)))
            reach = {rperms[i][writes[x][s]] for s in reach for i, rep in enumerate(reports) for x in rep}
        fails = [s for s in reach if any(writes[x][s][0] != x for x in range(p))]
        self.assertEqual(bool(fails), k > 1)
        if k > 1:
            self.assertTrue(all(writes[x][s][0] != x for s in fails for x in range(p)))

    def test_families(self):
        cases = {
            3: [((0, 1), (1, 2), (0, 2)), ((0,), (1,), (2,))],
            4: [((0, 1, 2), (1, 2, 3), (0, 3)), ((0, 1), (1, 2), (2, 3), (0, 3)), ((0,), (1,), (2,), (3,))],
            5: [((0, 1, 2), (2, 3, 4), (0, 2, 4), (1, 3)), ((0, 1, 2, 3), (1, 3, 4), (0, 2, 4)), ((0,), (1,), (2,), (3,), (4,))],
        }
        for p, reps_list in cases.items():
            for reports in reps_list:
                for n in (0, 1, 2, 3):
                    with self.subTest(p=p, n=n, reports=reports):
                        self.check_case(p, reports, n)

if __name__ == "__main__":
    unittest.main()
