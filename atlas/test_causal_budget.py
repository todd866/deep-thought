import unittest
from fractions import Fraction as F
def ratios(ws, n):
    assert len(ws) == 1 << n and all(w > 0 for w in ws) and sum(ws) <= 1
    return {m: sum(1 / w for w in ws[:m]) / (m * m) for m in (1 << k for k in range(n + 1))}
def harmonic(n):
    h = sum(F(1, i) for i in range(1, (1 << n) + 1))
    return [F(1, i) / h for i in range(1, (1 << n) + 1)], h
def priced(xs, ts, lam):
    return lam * lam * sum(ts) + sum(x * x / t for x, t in zip(xs, ts))

class OnlineClockTest(unittest.TestCase):
    def test_range_messages(self):
        for count in range(1, 11):
            for messages in range(1, count+1):
                width = (count+messages-1)//messages
                outcomes = {}
                for first in range(0, count, width):
                    size = min(width, count-first)
                    start = 1 << first
                    ws = [F(3, (size+2)*start)] * start
                    for i in range(first, first+size-1):
                        ws.extend([F(1, (size+2)*(1 << i))] * (1 << i))
                    self.assertEqual(sum(ws), 1)
                    rs = ratios(ws, first+size-1)
                    for i in range(first, first+size):
                        outcomes[i] = rs[1 << i]
                        self.assertEqual(outcomes[i], F(size+2, 3))
                self.assertEqual(max(outcomes.values()), F(width+2, 3))
                self.assertEqual(len(outcomes), count)

    def test_lower_bound_via_block_shares(self):
        for n in range(5):
            N = 1 << n
            bal = [F(4, n + 4)] + [F(1, (n + 4) << (k - 1)) for k in range(1, n + 1) for _ in range(1 << (k - 1))]
            inc = [F(i, N * (N + 1) // 2) for i in range(1, N + 1)]
            for ws in ([F(1, N)] * N, [F(1, 2 * N)] * N, harmonic(n)[0], bal, inc):
                rs = ratios(ws, n)
                ss = [ws[0]] + [sum(ws[1 << (k - 1):1 << k]) for k in range(1, n + 1)]
                self.assertEqual((sum(ss), rs[1]), (sum(ws), 1 / ss[0]))
                self.assertTrue(all(rs[1 << k] >= 1 / (4 * ss[k]) for k in range(1, n + 1)))
                self.assertLessEqual(1 / rs[1] + sum(1 / (4 * rs[1 << k]) for k in range(1, n + 1)), sum(ss))
                self.assertGreaterEqual(max(rs.values()), 1 + F(n, 3))
    def test_harmonic_upper_bound(self):
        for n in range(6):
            ws, h = harmonic(n)
            rs = ratios(ws, n)
            self.assertEqual((sum(ws), rs[1]), (1, h))
            self.assertTrue(all(ws[i - 1] * i == ws[0] for i in range(1, len(ws) + 1)))
            self.assertTrue(all(r == h * (m + 1) / (2 * m) <= h for m, r in rs.items()))
    def test_priced_budget_optimum_additive(self):
        xs = [F(-3, 2), F(1, 3), F(-5), F(4, 7), F(-1, 4)]
        for lam in (F(1, 2), F(1), F(3, 2)):
            ts = [abs(x) / lam for x in xs]
            opt = priced(xs, ts, lam)
            self.assertEqual(opt, sum(priced([x], [abs(x) / lam], lam) for x in xs))
            self.assertEqual(opt, 2 * lam * sum(abs(x) for x in xs))
            for i, x in enumerate(xs):
                for t in (abs(x) / (2 * lam), 2 * abs(x) / lam):
                    self.assertEqual(priced([x], [t], lam) - 2 * lam * abs(x), (lam * t - abs(x)) ** 2 / t)
                    self.assertGreater(priced(xs, ts[:i] + [t] + ts[i + 1:], lam), opt)
if __name__ == "__main__": unittest.main()
