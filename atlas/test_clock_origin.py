from itertools import product
import unittest


def obtainable(m, r, reversible, n):
    """Enumerate controllers, keeping words common to all starting phases."""
    words = set()
    for step in product(range(m), repeat=r*m):
        if reversible and any(len(set(step[p::r])) < m for p in range(r)):
            continue
        paths = []
        for phase in range(r):
            u = 0
            path = []
            for t in range(n):
                index = r*u + (phase+t) % r
                path.append(index)
                u = step[index]
            paths.append(path)
        for emit in product(range(2), repeat=r*m):
            runs = {tuple(emit[i] for i in p) for p in paths}
            if len(runs) == 1:
                words.update(runs)
    return words


class TestAnyWord(unittest.TestCase):
    def test_all_origins_do_not_expand_repertoire(self):
        for m in (1, 2):
            for rev in (False, True):
                baseline = obtainable(m, 1, rev, 8)
                for r in (2, 3):
                    self.assertEqual(obtainable(m, r, rev, 8), baseline)


T = 512
P = tuple(int(t > 0 and (t & (t - 1)) == 0) for t in range(T))
SUBSETS = [frozenset(h for h in range(4) if m & (1 << h)) for m in range(1, 16)]


def chrono_slots(S, horizon):
    times = [[t for t in range(horizon) if (h - t) % 4 in S] for h in range(4)]
    pos = [{t: i for i, t in enumerate(times[h])} for h in range(4)]
    return times, pos


def build_reversible(S):
    if len(S) == 4:
        m = T - 1
        nxt = [[(i + 1) % m] * 4 for i in range(m)]
        pulse = [[P[i]] * 4 for i in range(m)]
        return nxt, pulse
    times, pos = chrono_slots(S, T)
    m = 128 * len(S)
    nxt = [[0] * 4 for _ in range(m)]
    pulse = [[0] * 4 for _ in range(m)]
    for h in range(4):
        for i, t in enumerate(times[h]):
            pulse[i][h] = P[t]
            nxt[i][h] = pos[(h + 1) % 4][(t + 1) % T]
    return nxt, pulse


def build_deterministic(S):
    times, pos = chrono_slots(S, 257)
    sink = 64 * len(S) + 1
    m = sink + 1
    nxt = [[sink] * 4 for _ in range(m)]
    pulse = [[0] * 4 for _ in range(m)]
    for h in range(4):
        for i, t in enumerate(times[h]):
            pulse[i][h] = P[t]
            nxt[i][h] = pos[(h + 1) % 4][t + 1] if t < 256 else sink
    return nxt, pulse


def run_sender(nxt, pulse, s):
    slot, h = 0, s
    hist, states = [], []
    for _ in range(T):
        states.append((slot, h))
        hist.append(pulse[slot][h])
        slot, h = nxt[slot][h], (h + 1) % 4
    return tuple(hist), states


class TestPulseScheduleAutomata(unittest.TestCase):
    def test_schedule(self):
        self.assertEqual(len(P), T)
        self.assertEqual([t for t, v in enumerate(P) if v], [1 << k for k in range(9)])

    def test_reversible(self):
        for S in SUBSETS:
            nxt, pulse = build_reversible(S)
            m = len(nxt)
            self.assertEqual(m, 511 if len(S) == 4 else 128 * len(S))
            img = {(nxt[i][h], (h + 1) % 4) for i in range(m) for h in range(4)}
            self.assertEqual(len(img), 4 * m)
            self.assertTrue(all(0 <= i < m for i, _ in img))
            for s in S:
                hist, _ = run_sender(nxt, pulse, s)
                self.assertEqual(hist, P)

    def test_deterministic(self):
        for S in SUBSETS:
            nxt, pulse = build_deterministic(S)
            self.assertEqual(len(nxt), 64 * len(S) + 2)
            for s in S:
                hist, _ = run_sender(nxt, pulse, s)
                self.assertEqual(hist, P)

    def test_capacity_lower_bounds(self):
        for d in range(1, T - 1):
            self.assertTrue(any(P[k] != P[k + d] for k in range(T - d)))
        self.assertEqual(P[0], P[T - 1])
        for t1 in range(257):
            for t2 in range(t1 + 1, 257):
                self.assertNotEqual(P[t1 : t1 + T - t2], P[t2:T])
            for t2 in range(257, 261):
                self.assertNotEqual(P[t1 : t1 + T - t2], P[t2:T])
        for S in SUBSETS:
            n_ctx = (T - 1) * len(S)
            rev_lb = (n_ctx + 3) // 4
            nxt_r, pulse_r = build_reversible(S)
            self.assertEqual(len(nxt_r), rev_lb)
            self.assertGreaterEqual(4 * len(nxt_r), n_ctx)
            visited = {st for s in S for st in run_sender(nxt_r, pulse_r, s)[1][: T - 1]}
            self.assertEqual(len(visited), n_ctx)
            det_lb = max(sum((h - t) % 4 in S for t in range(257)) + 1 for h in range(4))
            nxt_d, _ = build_deterministic(S)
            self.assertEqual(len(nxt_d), det_lb)


if __name__ == "__main__":
    unittest.main()
