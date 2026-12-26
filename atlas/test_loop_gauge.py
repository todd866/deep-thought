import itertools
import math
import unittest
from fractions import Fraction


def parity(x: int) -> int:
    return bin(x).count("1") & 1


def prob_all_touched(L: int, t: int) -> Fraction:
    """Exact coupon-collector probability all L edges are hit in t i.i.d. draws."""
    num = sum((-1) ** k * math.comb(L, k) * (L - k) ** t for k in range(L + 1))
    return Fraction(num, L ** t)


def gauge_masks(verts: tuple[int, ...], L: int) -> tuple[int, int]:
    """Return (spin_mask, edge_mask) for flipping distinct vertices on cycle C_L."""
    if len(set(verts)) != len(verts):
        raise ValueError("gauge vertices must be distinct (without replacement)")
    s_mask = 0
    y_mask = 0
    for v in verts:
        s_mask ^= 1 << v
        y_mask ^= (1 << ((v - 1) % L)) ^ (1 << v)
    return s_mask, y_mask


def uniform_joint(L: int) -> list[list[Fraction]]:
    n = 1 << L
    p0 = Fraction(1, n * n)
    return [[p0] * n for _ in range(n)]


def edge_step(joint: list[list[Fraction]], L: int, M: int) -> list[list[Fraction]]:
    """Draw one edge uniformly (with replacement) and redraw y_e to match XOR w.p. M/(M+1)."""
    n = 1 << L
    nxt = [[Fraction(0)] * n for _ in range(n)]
    p_match = Fraction(M, L * (M + 1))
    p_mismatch = Fraction(1, L * (M + 1))
    for s in range(n):
        row_in = joint[s]
        row_out = nxt[s]
        for y in range(n):
            prob = row_in[y]
            if not prob:
                continue
            for e in range(L):
                xor_end = ((s >> e) ^ (s >> ((e + 1) % L))) & 1
                y_match = (y & ~(1 << e)) | (xor_end << e)
                y_mismatch = y_match ^ (1 << e)
                row_out[y_match] += prob * p_match
                row_out[y_mismatch] += prob * p_mismatch
    return nxt


def gauge_step(
    joint: list[list[Fraction]],
    L: int,
    subset_weights: list[tuple[tuple[int, ...], Fraction]],
) -> list[list[Fraction]]:
    """Apply a state-independent gauge kernel over subsets of distinct vertices."""
    if sum((w for _, w in subset_weights), Fraction(0)) != 1:
        raise ValueError("gauge weights must sum to 1")
    n = 1 << L
    nxt = [[Fraction(0)] * n for _ in range(n)]
    masks = [(gauge_masks(verts, L), w) for verts, w in subset_weights]
    for s in range(n):
        row_in = joint[s]
        for y in range(n):
            prob = row_in[y]
            if not prob:
                continue
            for (s_mask, y_mask), w in masks:
                nxt[s ^ s_mask][y ^ y_mask] += prob * w
    return nxt


def visible_law(joint: list[list[Fraction]], L: int) -> list[Fraction]:
    n = 1 << L
    return [sum((joint[s][y] for s in range(n)), Fraction(0)) for y in range(n)]


class TestCycleGaugeVisibleLaw(unittest.TestCase):
    L = 4
    M = 3
    STEPS = 7

    def _random_gauge_kernel(self) -> list[tuple[tuple[int, ...], Fraction]]:
        """State-independent gauge kernel on distinct vertex subsets (without replacement):
        k=0 w.p. 1/5; k=1 (asymmetric vertex weights) w.p. 2/5; k=2 distinct vertices w.p. 2/5.
        """
        L = self.L
        weights: list[tuple[tuple[int, ...], Fraction]] = [((), Fraction(1, 5))]
        v_norm = sum(range(1, L + 1))
        for v in range(L):
            weights.append(((v,), Fraction(2, 5) * Fraction(v + 1, v_norm)))
        pairs = list(itertools.combinations(range(L), 2))
        for pair in pairs:
            weights.append((pair, Fraction(2, 5) * Fraction(1, len(pairs))))
        return weights

    def _assert_visible_prediction(self, vis: list[Fraction], t: int) -> None:
        L, M = self.L, self.M
        n = 1 << L
        self.assertEqual(sum(vis, Fraction(0)), Fraction(1))

        bias = (Fraction(M - 1, M + 1) ** L) * prob_all_touched(L, t)
        for y, prob in enumerate(vis):
            sign = -1 if parity(y) else 1
            self.assertEqual(prob, Fraction(1, n) * (1 + sign * bias))

        emp_bias = sum(
            (-prob if parity(y) else prob for y, prob in enumerate(vis)),
            Fraction(0),
        )
        self.assertEqual(emp_bias, bias)

        # Every proper edge deletion (every non-empty proper kept subset K of E) is uniform
        for keep_mask in range(1, n - 1):
            marginal: dict[int, Fraction] = {}
            for y, prob in enumerate(vis):
                key = y & keep_mask
                marginal[key] = marginal.get(key, Fraction(0)) + prob
            k = bin(keep_mask).count("1")
            expected = Fraction(1, 1 << k)
            self.assertEqual(len(marginal), 1 << k)
            for prob in marginal.values():
                self.assertEqual(prob, expected)

    def test_exact_joint_evolution_with_and_without_random_gauge_flips(self) -> None:
        L, M = self.L, self.M
        gauge_kernel = self._random_gauge_kernel()
        expected_biases = {
            0: Fraction(0),
            1: Fraction(0),
            2: Fraction(0),
            3: Fraction(0),
            4: Fraction(3, 512),
            5: Fraction(15, 1024),
            6: Fraction(195, 8192),
            7: Fraction(525, 16384),
        }

        joint_plain = uniform_joint(L)
        joint_gauge = uniform_joint(L)

        for t in range(self.STEPS + 1):
            self.assertEqual(joint_gauge, joint_plain)

            vis_plain = visible_law(joint_plain, L)
            vis_gauge = visible_law(joint_gauge, L)
            self.assertEqual(vis_gauge, vis_plain)

            self._assert_visible_prediction(vis_plain, t)
            self.assertEqual(
                (Fraction(M - 1, M + 1) ** L) * prob_all_touched(L, t),
                expected_biases[t],
            )

            if t < self.STEPS:
                joint_plain = edge_step(joint_plain, L, M)
                # Alternate gauge-after and gauge-before edge update to check both orders from this preparation
                if t % 2 == 0:
                    joint_gauge = gauge_step(edge_step(joint_gauge, L, M), L, gauge_kernel)
                else:
                    joint_gauge = edge_step(gauge_step(joint_gauge, L, gauge_kernel), L, M)

    def test_gauge_move_nontrivial_and_preserves_discrepancy(self) -> None:
        L = self.L

        def discrepancy(s: int, y: int) -> int:
            d = 0
            for e in range(L):
                xor_end = ((s >> e) ^ (s >> ((e + 1) % L))) & 1
                d |= (((y >> e) & 1) ^ xor_end) << e
            return d

        s0, y0 = 0b0101, 0b1011
        for v in range(L):
            s_mask, y_mask = gauge_masks((v,), L)
            s1, y1 = s0 ^ s_mask, y0 ^ y_mask
            self.assertNotEqual((s1, y1), (s0, y0))
            self.assertEqual((s1 ^ s_mask, y1 ^ y_mask), (s0, y0))
            self.assertEqual(discrepancy(s1, y1), discrepancy(s0, y0))
            self.assertEqual(parity(y1), parity(y0))


if __name__ == "__main__":
    unittest.main()
