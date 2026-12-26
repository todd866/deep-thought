import random
import unittest

from atlas.knot_recovery import inverse_single_bit_witness, recover_root_b, recovery_taps
from atlas.record_knot import ball, evolve, step


ROOT = ()


def gf2_rank(rows):
    """Exact row rank for integer bitsets."""
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot in pivots:
                row ^= pivots[pivot]
            else:
                pivots[pivot] = row
                break
    return len(pivots)


class KnotRecoveryTests(unittest.TestCase):
    def test_arbitrary_fields_and_varied_ticks(self):
        rng = random.Random(0xB17B17)
        sites = [node for depth in range(5) for node in ball(radius=depth)
                 if len(node) == depth]
        for n in range(5):
            for _ in range(40):
                a = {node for node in sites if rng.randrange(2)}
                b = {node for node in sites if rng.randrange(2)}
                snapshot = evolve((a, b), n + 1)
                self.assertEqual(recover_root_b(snapshot, n), int(ROOT in b))

    def test_every_tap_has_an_inverse_single_bit_witness(self):
        for n in range(5):
            taps = set(recovery_taps(n))
            for channel, node in taps:
                self.assertEqual(inverse_single_bit_witness(channel, node, n), 1)
                other = "B" if channel == "A" else "A"
                if (other, node) not in taps:
                    self.assertEqual(inverse_single_bit_witness(other, node, n), 0)

    def test_matched_layers_have_full_joint_row_rank(self):
        # At time n+1, A(v) and B(v) are balls of radii n and n+1 in x.
        for n in range(4):
            sites = sorted(ball(radius=n))
            columns = sorted({node for center in sites for node in ball(center, n + 1)})
            column = {node: bit for bit, node in enumerate(columns)}
            rows = []
            labels = []
            for channel, radius in (("A", n), ("B", n + 1)):
                for center in sites:
                    rows.append(sum(1 << column[node] for node in ball(center, radius)))
                    labels.append((channel, center))
            full = gf2_rank(rows)
            self.assertEqual(full, len(rows))

            # The root input bit is the recovery row: each listed tap is
            # indispensable, while an untapped channel is not a substitute.
            root = 1 << column[ROOT]
            selected = set(recovery_taps(n))
            for index, label in enumerate(labels):
                reduced = rows[:index] + rows[index + 1:] + [root]
                expected = full if label in selected else full - 1
                self.assertEqual(gf2_rank(reduced), expected)


    def test_exterior_sensors_cannot_replace_a_missing_site(self):
        rng = random.Random(3027)
        for n in range(3):
            interior = sorted(ball(radius=n))
            candidates = sorted(ball(radius=n + 3) - set(interior))
            for _ in range(5):
                outside = rng.sample(candidates, 3**(n+1) - 1)
                centers = interior + outside
                index = {ROOT: 0}
                rows = []
                for v in centers:
                    for radius in (n, n + 1):
                        rows.append(sum(1 << index.setdefault(w, len(index))
                                        for w in ball(v, radius)))
                self.assertEqual(gf2_rank(rows), len(rows))
                for i in range(len(interior)):
                    reduced = rows[:2*i] + rows[2*i+2:]
                    self.assertEqual(gf2_rank(reduced + [1]), len(reduced) + 1)

    def test_two_adjacent_holes_are_invisible_after_preparation(self):
        # Store zeroes as differences from the all-ones fixed point.
        # OR is everywhere true precisely when the two sets of holes are disjoint.
        pair = {ROOT, (0,)}
        holes = (pair, pair)
        for t in range(1, 9):
            holes = step(holes)
            a, b = holes
            self.assertTrue(a.isdisjoint(b))
            for radius, layer in ((t-1, a), (t, b)):
                self.assertEqual(layer, ball(ROOT, radius) ^ ball((0,), radius))
                self.assertEqual(len(layer), 2 * 3**radius)


if __name__ == "__main__":
    unittest.main()
