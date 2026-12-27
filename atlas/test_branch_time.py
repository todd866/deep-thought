import unittest
from itertools import product
from math import comb
from atlas.branch_time import parity, prepare, root_period, root_record, root_trace, step, undo


class BranchTimeTests(unittest.TestCase):
    def test_bijection_through_depth2(self) -> None:
        for d in range(3):
            size, m = (1 << (d + 1)) - 1, (1 << d) - 1
            states, images = list(product((None, 0, 1), repeat=size)), set()
            for s in states:
                nxt, prev = step(s), undo(s)
                self.assertEqual((nxt[m:], prev[m:], undo(nxt), step(prev)), (s[m:], s[m:], s, s))
                images.add(nxt)
            self.assertEqual(len(images), len(states))

    def test_closed_form_and_period_through_depth3(self) -> None:
        for d in range(4):
            period = root_period(d)
            self.assertTrue(period > d and (period & (period - 1)) == 0 and period // 2 <= d)
            horizon = 3 * period
            for bits in product((0, 1), repeat=1 << d):
                init, p = prepare(bits), parity(bits)
                trace = root_trace(init, horizon)
                expected = tuple(p if comb(t, d) & 1 else None for t in range(horizon))
                self.assertEqual(trace, expected)
                self.assertEqual(expected, tuple(root_record(bits, t) for t in range(horizon)))
                self.assertEqual(trace[:-period], trace[period:])
                for k in range(1, period):
                    self.assertNotEqual(trace[:-k], trace[k:])
                cur = init
                for _ in range(period):
                    cur = step(cur)
                self.assertEqual(cur, init)

    def test_depth2_parity_negative_control(self) -> None:
        a, b = (1, 0, 0, 0), (0, 0, 1, 0)
        self.assertTrue(a != b and parity(a) == parity(b))
        period, sa, sb = root_period(2), prepare(a), prepare(b)
        self.assertEqual(root_trace(sa, 3 * period), root_trace(sb, 3 * period))
        ca, cb = sa, sb
        for _ in range(period):
            self.assertEqual(ca[0], cb[0])
            self.assertNotEqual(ca, cb)
            ca, cb = step(ca), step(cb)
        self.assertEqual((ca, cb), (sa, sb))

    def test_malformed_inputs(self) -> None:
        for bad in ((), (0, 1, 0), (None,), (2,), (True,), "01", b"\x00\x01", 7):
            self.assertRaises(ValueError, prepare, bad)
            self.assertRaises(ValueError, root_record, bad, 0)
        for bad in ((None,), (2,), (-1,), (True,), "01", b"\x01", 7):
            self.assertRaises(ValueError, parity, bad)
        for bad in ((), (0, 1), (0, 1, 0, 1), (2,), (True,), ("0",), "010", b"\x00\x01\x00", 7):
            self.assertRaises(ValueError, step, bad)
            self.assertRaises(ValueError, undo, bad)
            self.assertRaises(ValueError, root_trace, bad, 0)
        for bad in (-1, True, False, 1.5, "2"):
            self.assertRaises(ValueError, root_trace, (0,), bad)
            self.assertRaises(ValueError, root_record, (0,), bad)
            self.assertRaises(ValueError, root_period, bad)

    def test_each_level_as_a_clock_bit(self) -> None:
        for d in range(1, 10):
            state = prepare((1,) + (0,)*((1 << d)-1))
            for t in range(2*root_period(d)):
                for bit in range(d.bit_length()):
                    height = 1 << bit
                    left = (1 << (d-height))-1
                    self.assertEqual(state[left] is not None, bool(t & height))
                state = step(state)

    def test_gate_rigidity(self) -> None:
        # Index 2 stands for blank. Cases with just one blank child
        # are never visited in a synchronously prepared complete tree.
        from itertools import permutations
        perms = tuple(permutations(range(3)))
        passed = []
        for gates in product(perms, repeat=5):
            # First four entries for (0,0), (0,1), (1,0), (1,1).
            if any(gates[k][2] != p or gates[k][p] not in (2, p)
                   for k, p in enumerate((0, 1, 1, 0))):
                continue
            idle = gates[4]
            if idle[2] != 2:
                continue
            if all(idle[p] in (p, 2) for p in (0, 1)):
                passed.append(gates)
        zero, one = (2, 1, 0), (0, 2, 1)
        self.assertEqual(passed, [(zero, one, one, zero, (0, 1, 2))])

    def test_extra_storage_changes_rhythm(self) -> None:
        # A bit can now be displayed in either of two different phases.
        # Cycle blank -> (bit, A) -> (bit, B) -> blank.
        def move(q, a, b):
            if a is None or b is None:
                return q
            bit = a[0] ^ b[0]
            if q is None:
                return bit, 0
            if q[0] != bit:
                return q
            return (bit, 1) if q[1] == 0 else None

        alphabet = (None, (0, 0), (0, 1), (1, 0), (1, 1))
        for a, b in product(alphabet, repeat=2):
            self.assertEqual({move(q, a, b) for q in alphabet}, set(alphabet))
        for depth in range(1, 4):
            for bits in product((0, 1), repeat=1 << depth):
                m = len(bits)-1
                s = (None,)*m+tuple((x, 0) for x in bits)
                trace = []
                for _ in range(15):
                    trace.append(None if s[0] is None else s[0][0])
                    s = tuple(move(s[i], s[2*i+1], s[2*i+2]) for i in range(m))+s[m:]
                p = parity(bits)
                self.assertEqual(trace[:depth+1], [None]*depth+[p])
                self.assertTrue(set(trace) <= {None, p})
                if depth == 1:
                    self.assertEqual(trace, [None, p, p]*5)
