"""Independent graph colouring and readout checks for the 14-phase rotor."""
from itertools import combinations, product
import unittest

PHASES = 14


def conflict_graph(steps, n=PHASES):
    adj = [set() for _ in range(n)]
    for x in range(n):
        for u, v in combinations({(x + s) % n for s in steps}, 2):
            adj[u].add(v)
            adj[v].add(u)
    return adj


def find_colouring(adj, k):
    n = len(adj)
    colours = [-1] * n

    def backtrack(v, used):
        if v == n:
            return True
        forbidden = {colours[u] for u in adj[v] if colours[u] != -1}
        for c in range(min(k, used + 1)):
            if c not in forbidden:
                colours[v] = c
                if backtrack(v + 1, max(used, c + 1)):
                    return True
                colours[v] = -1
        return False

    return colours if backtrack(0, 0) else None


def min_alphabet(steps, n=PHASES):
    adj = conflict_graph(steps, n)
    for k in range(1, n + 1):
        colouring = find_colouring(adj, k)
        if colouring is not None:
            return k, colouring
    raise AssertionError("unreachable")


def trace_phases(start, moves, n=PHASES):
    phase = start
    path = [phase]
    for step in moves:
        phase = (phase + step) % n
        path.append(phase)
    return tuple(path)


class SlipPaletteTest(unittest.TestCase):
    def test_minimum_fixed_alphabet(self):
        for steps, expected in (((1, 7), 3), ((0, 1, 7), 5)):
            adj = conflict_graph(steps)
            self.assertIsNone(find_colouring(adj, expected - 1))
            k, colouring = min_alphabet(steps)
            self.assertEqual(k, expected)
            self.assertEqual(len(set(colouring)), expected)
            for x in range(PHASES):
                succs = {(x + s) % PHASES for s in steps}
                self.assertEqual(len({colouring[u] for u in succs}), len(succs))

    def test_alternating_binary_readouts(self):
        first = [int((p % 7) in {1, 3, 5}) for p in range(PHASES)]
        second = [int((p % 7) in {0, 2, 4}) for p in range(PHASES)]
        joint = list(zip(first, second))
        self.assertEqual(len(set(joint)), 3)
        for x in range(PHASES):
            u, v = (x + 1) % PHASES, (x + 7) % PHASES
            self.assertNotEqual(joint[u], joint[v])
        self.assertEqual(
            [x for x in range(PHASES) if first[(x + 1) % PHASES] == first[(x + 7) % PHASES]],
            [6, 13],
        )
        self.assertEqual(
            [x for x in range(PHASES) if second[(x + 1) % PHASES] == second[(x + 7) % PHASES]],
            [5, 12],
        )

    def test_single_fixed_bit_fails_even_with_delayed_decoding(self):
        swapped = [
            (trace_phases(x, (1, 7)), trace_phases(x, (7, 1)))
            for x in range(PHASES)
        ]
        for x, (a, b) in enumerate(swapped):
            self.assertEqual((a[0], b[0]), (x, x))
            self.assertNotEqual(a[1], b[1])
            self.assertEqual(a[-1], b[-1])

        for mask in range(1 << PHASES):
            colliding = [
                x
                for x, (a, b) in enumerate(swapped)
                if tuple((mask >> p) & 1 for p in a) == tuple((mask >> p) & 1 for p in b)
            ]
            self.assertGreaterEqual(len(colliding), 2)
            self.assertTrue(any(x % 2 == 0 for x in colliding))
            self.assertTrue(any(x % 2 == 1 for x in colliding))

    def test_blind_record(self):
        def ask(prev, phase):
            return phase % 7 == 0 if prev % 7 == 6 else phase % 7 % 2 == 1

        for n in range(1, 8):
            for a in range(14):
                seen = set()
                for slot in range(2):
                    for moves in product((1, 7), repeat=n):
                        path = trace_phases(a, (moves[t//2] if t%2 == slot else 0
                                               for t in range(2*n)))
                        flag = path[1] != a
                        evens, bits = [a], []
                        for t in range(2, 2*n+1, 2):
                            x = evens[-1]
                            bit = ask(x, path[t])
                            bits.append(bit)
                            evens.append((x + (1 if bit == ask(x, (x+1)%14) else 7)) % 14)
                        recovered = tuple(evens[(t+flag)//2] for t in range(2*n+1))
                        self.assertEqual(recovered, path)
                        seen.add((flag, *bits))
                self.assertEqual(len(seen), 2**(n+1))
