import unittest
from fractions import Fraction as F
from itertools import islice, product
from math import ceil

Z = F(0)
def tick(a, p): return (-p[1], p[0] - a)
def inv_tick(a, p): return (p[1] + a, -p[0])
def linf(p): return max(abs(p[0]), abs(p[1]))

def run_mode(p, r, rounds):
    bits = []
    for _ in range(rounds):
        r /= 2
        for _ in range(2):
            bits.append(1 if p[0] > 0 else -1)
            p = tick(bits[-1] * r, p)
    return p, tuple(bits)
def inv_mode(p, r, bits):
    h = r / (1 << (len(bits) // 2))
    for i in range(len(bits) - 1, -1, -2):
        p, h = inv_tick(bits[i - 1] * h, inv_tick(bits[i] * h, p)), h * 2
    return p
def run_bank(states, n):
    out = [run_mode(p, F(1, 1 << j), max(0, n - j)) for j, p in enumerate(states)]
    return tuple(p for p, _ in out), tuple(b for _, w in out for b in w)
def inv_bank(res, word, n):
    it = iter(word)
    return tuple(inv_mode(p, F(1, 1 << j), tuple(islice(it, 2 * max(0, n - j)))) for j, p in enumerate(res))
def rational_cells(r, e):
    m = ceil(r / e)
    return m, 2 * r / m, tuple(F(2 * i + 1 - m, m) * r for i in range(m))
def run_rational(p, r, e):
    m, w, cs = rational_cells(r, e)
    if m == 1: return p, ()
    a1, a2 = cs[min(m - 1, (p[0] + r) // w)], -cs[min(m - 1, (p[1] + r) // w)]
    return tick(a2, tick(a1, p)), (a1, a2)
def inv_rational(p, ps): return inv_tick(ps[0], inv_tick(ps[1], p)) if ps else p

class TestTaperedBank(unittest.TestCase):
    def test_worst_case_grids(self):
        for n in (1, 2, 3):
            eps = F(1, 1 << n)
            for j in range(n + 2):
                r, d = F(1, 1 << j), 1 << ((k := max(0, n - j)) + 1)
                xs = {F(i, d) * r for i in range(-d, d + 1)} | {r * F(t, 3) for t in (-2, -1, 1, 2)}
                out = [run_mode(pt, r, k) for pt in product(xs, repeat=2)]
                self.assertTrue(all(len(w) == 2 * k and linf(p) <= eps for p, w in out))
                self.assertEqual(max(linf(p) for p, _ in out), eps if j <= n else r)

    def test_centres_and_inverse(self):
        for n in (1, 2, 3):
            eps, bits, modes = F(1, 1 << n), n * (n + 1), []
            for j in range(n):
                r, ax = F(1, 1 << j), [F(2 * i + 1 - (1 << (n - j)), 1 << n) for i in range(1 << (n - j))]
                self.assertTrue((ax[0], ax[-1]) == (-r + eps, r - eps) and all(b - a == 2 * eps for a, b in zip(ax, ax[1:])))
                modes.append(list(product(ax, repeat=2)))
            out = [run_bank(st, n) for st in product(*modes)]
            self.assertTrue(all(len(w) == bits and res == ((Z, Z),) * n for res, w in out))
            self.assertEqual(len({w for _, w in out}), 1 << bits)
            for fx, fy in ((F(3, 7), F(-5, 11)), (F(-1), F(1, 3)), (Z, F(2, 5))):
                pts = tuple((F(1, 1 << j) * fx, F(1, 1 << j) * fy) for j in range(n + 1))
                res, w = run_bank(pts, n)
                self.assertTrue(len(w) == bits and all(linf(p) <= eps for p in res) and any(p != (Z, Z) for p in res[:n]))
                self.assertEqual(inv_bank(res, w, n), pts)

    def test_arbitrary_rational_cells(self):
        cases = ((F(5, 2), F(1)), (F(7, 4), F(1, 2)), (F(6, 5), F(2, 5)), (F(11, 6), F(5, 9)), (F(2, 3), F(3, 4)), (F(3, 7), F(3, 7)))
        for r, e in cases:
            m, w, cs = rational_cells(r, e)
            self.assertTrue(m == ceil(r / e) and w / 2 <= e and (m == 1 or r / (m - 1) > e))
            self.assertTrue((cs[0], cs[-1]) == (-r + w / 2, r - w / 2) and all(b - a == w for a, b in zip(cs, cs[1:])))
            for cx, cy in product(cs, repeat=2):
                res, ps = run_rational((cx, cy), r, e)
                self.assertEqual((res, ps), (((Z, Z), (cx, -cy)) if m > 1 else ((cx, cy), ())))
                self.assertTrue(inv_rational(res, ps) == (cx, cy) and (m == 1 or cy == 0 or tick(cy, tick(cx, (cx, cy))) != (Z, Z)))
            xs = [-r + i * w / 2 for i in range(2 * m + 1)] + [r * F(2, 7), -r * F(4, 9)]
            out = [(pt, *run_rational(pt, r, e)) for pt in product(xs, repeat=2)]
            self.assertTrue(all(linf(res) <= w / 2 and inv_rational(res, ps) == pt for pt, res, ps in out) and max(linf(res) for _, res, _ in out) == w / 2)
        e, radii = F(3, 5), (F(5, 3), F(4, 5), F(1, 2))
        bank = [[run_rational(p, r, e) for p, r in zip(st, radii)] for st in product(*(product(rational_cells(r, e)[2], repeat=2) for r in radii))]
        self.assertTrue(all(all(p == (Z, Z) for p, _ in row) and sum(len(ps) for _, ps in row) == 4 for row in bank) and len({tuple(a for _, ps in row for a in ps) for row in bank}) == 36)

if __name__ == "__main__": unittest.main()
