"""Open-loop phase-alphabet threshold and colliding histories on the Z14 rotor."""
from itertools import product
from atlas.test_slip_palette import find_colouring
import random
import unittest

PHASES = 14
MOVES = (1, 7)


def trace_phases(start, moves):
    phase = start
    path = [phase]
    for step in moves:
        phase = (phase + step) % PHASES
        path.append(phase)
    return tuple(path)


def select(prev):
    return prev % 7 == 6


def ask(question, phase):
    return phase % 7 == 0 if question else phase % 7 % 2 == 1


def answer(prev, bit):
    step = 1 if bit == ask(select(prev), (prev + 1) % PHASES) else 7
    return (prev + step) % PHASES


def adaptive_record(path):
    return tuple(ask(select(prev), curr) for prev, curr in zip(path, path[1:]))


def adaptive_recover(start, bits):
    phase = start
    path = [phase]
    for bit in bits:
        phase = answer(phase, bit)
        path.append(phase)
    return tuple(path)


def build_colliding_blocks(start, sensors):
    phase = start
    blocks = []
    for block_idx in range(len(sensors) // 8):
        s7 = sensors[8 * block_idx + 6]
        prefix = None
        target = None
        for sevens in range(7):
            cand = (7,) * sevens + (1,) * (6 - sevens)
            reached = (phase + sum(cand)) % PHASES
            if s7[(reached + 1) % PHASES] == s7[(reached + 7) % PHASES]:
                prefix, target = cand, reached
                break
        if prefix is None:
            raise AssertionError("every binary sensor collides on a reachable C7")
        blocks.append((prefix + (1, 7), prefix + (7, 1)))
        phase = (target + 8) % PHASES
    return tuple(blocks), phase


class SlipOpenLoopTest(unittest.TestCase):
    def test_minimum_fixed_in_advance_alphabet_threshold(self):
        for start in range(PHASES):
            reachable = {start}
            for move in range(1, 15):
                if move <= 8:
                    enumerated = {
                        trace_phases(start, seq)[-1]
                        for seq in product(MOVES, repeat=move - 1)
                    }
                    self.assertEqual(reachable, enumerated)

                expected = 2 if move <= 6 else 3
                adj = [set() for _ in range(PHASES)]
                next_reachable = set()
                for x in reachable:
                    u, v = (x + 1) % PHASES, (x + 7) % PHASES
                    adj[u].add(v)
                    adj[v].add(u)
                    next_reachable.add(u)
                    next_reachable.add(v)

                self.assertEqual(sum(len(nbrs) for nbrs in adj) // 2, min(move, 7))
                self.assertIsNone(find_colouring(adj, expected - 1))
                colouring = find_colouring(adj, expected)
                self.assertIsNotNone(colouring)
                self.assertEqual(len({colouring[y] for y in next_reachable}), expected)
                for x in reachable:
                    self.assertNotEqual(
                        colouring[(x + 1) % PHASES],
                        colouring[(x + 7) % PHASES],
                    )

                if move >= 7:
                    coset = {p for p in range(PHASES) if p % 2 == (start + move - 1) % 2}
                    self.assertEqual(reachable, coset)

                reachable = next_reachable

    def test_random_time_varying_binary_sensors_and_adaptive_recovery(self):
        rng = random.Random(20261221)
        schedules = [
            tuple(tuple(rng.randrange(2) for _ in range(PHASES)) for _ in range(48))
            for _ in range(16)
        ]
        # Also include deterministic schedules built from the two SlipPalette questions.
        q0 = tuple(int(ask(False, p)) for p in range(PHASES))
        q1 = tuple(int(ask(True, p)) for p in range(PHASES))
        schedules.append(tuple(q0 if t % 2 == 0 else q1 for t in range(48)))

        for sensors in schedules:
            for start in range(PHASES):
                blocks, expected_end = build_colliding_blocks(start, sensors)
                self.assertEqual(len(blocks), 6)

                # Verify each 8-move block diverges at move 7 with equal bit and reconnects at move 8.
                cur = start
                for b, (blk_a, blk_b) in enumerate(blocks):
                    pa = trace_phases(cur, blk_a)
                    pb = trace_phases(cur, blk_b)
                    self.assertEqual(pa[:7], pb[:7])
                    self.assertNotEqual(pa[7], pb[7])
                    self.assertEqual(sensors[8 * b + 6][pa[7]], sensors[8 * b + 6][pb[7]])
                    self.assertEqual(pa[8], pb[8])
                    cur = pa[8]
                self.assertEqual(cur, expected_end)

                move_words = set()
                paths = set()
                open_loop_records = set()
                endpoints = set()
                adaptive_records = set()

                for choice in product(*blocks):
                    moves = tuple(step for blk in choice for step in blk)
                    self.assertEqual(len(moves), 48)
                    path = trace_phases(start, moves)
                    record = tuple(sensors[t][path[t + 1]] for t in range(48))
                    move_words.add(moves)
                    paths.add(path)
                    open_loop_records.add(record)
                    endpoints.add(path[-1])

                    bits = adaptive_record(path)
                    self.assertEqual(len(bits), 48)
                    self.assertEqual(adaptive_recover(start, bits), path)
                    adaptive_records.add(bits)

                self.assertEqual(len(move_words), 1 << 6)
                self.assertEqual(len(paths), 1 << 6)
                self.assertEqual(len(open_loop_records), 1)
                self.assertEqual(endpoints, {expected_end})
                self.assertEqual(len(adaptive_records), 1 << 6)

    def test_adaptive_slip_palette_exhaustive_short_histories(self):
        for x in range(PHASES):
            q = select(x)
            self.assertNotEqual(ask(q, (x + 1) % PHASES), ask(q, (x + 7) % PHASES))
            for step in MOVES:
                nxt = (x + step) % PHASES
                self.assertEqual(answer(x, ask(q, nxt)), nxt)

        for start in range(PHASES):
            seen_records = set()
            for moves in product(MOVES, repeat=8):
                path = trace_phases(start, moves)
                bits = adaptive_record(path)
                self.assertEqual(adaptive_recover(start, bits), path)
                seen_records.add(bits)
            self.assertEqual(len(seen_records), 1 << 8)

    def test_joint_sensor(self):
        # Each column uses half the labels. Mix the rotor readings by a
        # different permutation per column, with the same first output bit
        # on columns 0 and 6. The last edge alone has to collide.
        rng = random.Random(137)
        for d in range(1, 10):
            size = 2**(d-1)
            columns = [rng.sample(range(size), size) for _ in range(7)]
            initial = tuple(rng.randrange(14) for _ in range(d))

            def sensor(y):
                k = (y[0] - initial[0]) % 7
                j = sum(((u-v) % 7) << i for i, (u, v) in enumerate(zip(y[1:], initial[1:])))
                return ((k % 2)*size + columns[k][j]) * 13 % (2*size)

            for k in range(7):
                x = ((initial[0]+k+7*(6-k)) % 14, *initial[1:])
                results = {}
                for steps in product(MOVES, repeat=d):
                    y = tuple((p+s) % 14 for p, s in zip(x, steps))
                    end = tuple((p+8-s) % 14 for p, s in zip(y, steps))
                    self.assertEqual(end, tuple((p+8) % 14 for p in x))
                    results.setdefault(sensor(y), set()).add(y)
                self.assertEqual(len(results), size if k == 6 else 2*size)
                self.assertEqual(sum(map(len, results.values())), 2*size)
