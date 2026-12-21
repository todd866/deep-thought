"""Independent bipartite-graph checks for orbit-latency one-bit separation."""
from collections import deque
from itertools import product
from random import Random
import unittest


def add(moduli, x, y):
    return tuple((a + b) % m for a, b, m in zip(x, y, moduli))


def scale(moduli, k, x):
    return tuple((k * a) % m for a, m in zip(x, moduli))


def element_order(moduli, x):
    zero = (0,) * len(moduli)
    cur = x
    k = 1
    while cur != zero:
        cur = add(moduli, cur, x)
        k += 1
    return k


def has_odd_annihilator(moduli, delta, delay):
    zero = (0,) * len(moduli)
    return any(scale(moduli, k, delta) == zero for k in range(1, delay + 1, 2))


def successor_pair_layers(moduli, start, b, delta, max_delay):
    """Yield (delay, [(x+b, x+b+delta), ...]) for delay = 1..max_delay."""
    b_delta = add(moduli, b, delta)
    states = {start}
    for delay in range(1, max_delay + 1):
        yield delay, [(add(moduli, x, b), add(moduli, x, b_delta)) for x in states]
        states = {add(moduli, x, step) for x in states for step in (b, b_delta)}


def successor_pairs(moduli, start, b, delta, delay):
    pairs = []
    for _, layer in successor_pair_layers(moduli, start, b, delta, delay):
        pairs = layer
    return pairs


def two_coloring(edges):
    """Return a proper 2-coloring dict if edges form a bipartite graph, else None."""
    adj = {}
    for u, v in edges:
        if u == v:
            return None
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    color = {}
    for root in adj:
        if root in color:
            continue
        color[root] = 0
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in color:
                    color[v] = 1 - color[u]
                    queue.append(v)
                elif color[v] == color[u]:
                    return None
    return color


def first_failure_delay(moduli, start, b, delta, max_delay):
    for delay, pairs in successor_pair_layers(moduli, start, b, delta, max_delay):
        if two_coloring(pairs) is None:
            return delay
    return None


def trace_states(moduli, start, moves):
    cur = start
    path = [cur]
    for move in moves:
        cur = add(moduli, cur, move)
        path.append(cur)
    return tuple(path)


def colliding_paths(moduli, start, b, delta, index):
    """Build two (k+1)-move paths swapping +delta on move k vs k+1 (k odd)."""
    k = element_order(moduli, delta)
    b_delta = add(moduli, b, delta)
    prefix = (b_delta,) * index + (b,) * (k - 1 - index)
    moves_a = prefix + (b, b_delta)
    moves_b = prefix + (b_delta, b)
    return moves_a, moves_b, trace_states(moduli, start, moves_a), trace_states(moduli, start, moves_b)


class OrbitLatencyTest(unittest.TestCase):
    def test_sweep_cyclic_and_product_groups(self):
        groups = [(n,) for n in range(2, 16)] + [
            (2, 2),
            (2, 3),
            (2, 4),
            (3, 3),
            (2, 5),
            (2, 6),
            (3, 4),
            (3, 5),
            (2, 2, 3),
        ]
        for moduli in groups:
            zero = (0,) * len(moduli)
            shifted_start = tuple(1 % m for m in moduli)
            shifted_b = tuple((i + 1) % m for i, m in enumerate(moduli))
            for delta in product(*(range(m) for m in moduli)):
                if delta == zero:
                    continue
                order = element_order(moduli, delta)
                max_delay = max(order + 2, 8)
                for start, b in ((zero, zero), (shifted_start, shifted_b)):
                    for delay, pairs in successor_pair_layers(
                        moduli, start, b, delta, max_delay
                    ):
                        coloring = two_coloring(pairs)
                        expected = not has_odd_annihilator(moduli, delta, delay)
                        self.assertEqual(coloring is not None, expected)
                        self.assertEqual(expected, order % 2 == 0 or delay < order)
                        if coloring is not None:
                            for u, v in pairs:
                                self.assertNotEqual(coloring[u], coloring[v])

    def test_same_group_order_different_thresholds(self):
        # Order 9: Z/9Z has thresholds 3 and 9, while Z/3Z x Z/3Z always fails at 3.
        self.assertEqual(first_failure_delay((9,), (0,), (1,), (1,), 12), 9)
        self.assertEqual(first_failure_delay((9,), (0,), (1,), (3,), 12), 3)
        for delta in product(range(3), range(3)):
            if delta != (0, 0):
                self.assertEqual(first_failure_delay((3, 3), (0, 0), (1, 0), delta, 12), 3)

        # Order 15: Z/15Z hits thresholds 3, 5, and 15 depending on delta.
        self.assertEqual(first_failure_delay((15,), (2,), (4,), (5,), 17), 3)
        self.assertEqual(first_failure_delay((15,), (2,), (4,), (3,), 17), 5)
        self.assertEqual(first_failure_delay((15,), (2,), (4,), (1,), 17), 15)

        # Order 12: finite odd threshold vs unbounded separation within same group order.
        self.assertEqual(first_failure_delay((12,), (0,), (1,), (4,), 14), 3)
        self.assertIsNone(first_failure_delay((12,), (0,), (1,), (2,), 14))
        self.assertEqual(first_failure_delay((2, 6), (0, 0), (1, 1), (0, 2), 14), 3)
        self.assertIsNone(first_failure_delay((2, 6), (0, 0), (1, 1), (1, 2), 14))

    def test_combining_odd_and_even_orders(self):
        # Pairing an odd-order coordinate with an even-order coordinate removes the obstruction.
        self.assertEqual(first_failure_delay((3, 2), (0, 0), (0, 1), (1, 0), 12), 3)
        self.assertIsNone(first_failure_delay((3, 2), (0, 0), (0, 1), (0, 1), 12))
        self.assertIsNone(first_failure_delay((3, 2), (0, 0), (0, 1), (1, 1), 12))

        self.assertEqual(first_failure_delay((5, 4), (1, 2), (2, 1), (1, 0), 22), 5)
        self.assertIsNone(first_failure_delay((5, 4), (1, 2), (2, 1), (0, 2), 22))
        self.assertIsNone(first_failure_delay((5, 4), (1, 2), (2, 1), (1, 2), 22))
        self.assertIsNone(first_failure_delay((5, 4), (1, 2), (2, 1), (1, 1), 22))

        # Pairing two odd orders pushes the threshold out to lcm(3, 5) = 15.
        self.assertEqual(first_failure_delay((3, 5), (0, 0), (1, 2), (1, 0), 17), 3)
        self.assertEqual(first_failure_delay((3, 5), (0, 0), (1, 2), (0, 1), 17), 5)
        self.assertEqual(first_failure_delay((3, 5), (0, 0), (1, 2), (1, 1), 17), 15)

        # Z/7Z x Z/2Z mirrors Z/14Z: (1, 0) fails at 7, while (1, 1) separates for all D.
        self.assertEqual(first_failure_delay((7, 2), (0, 0), (1, 1), (1, 0), 16), 7)
        self.assertIsNone(first_failure_delay((7, 2), (0, 0), (1, 1), (1, 1), 16))

    def test_plus_one_plus_seven_mod_14(self):
        moduli = (14,)
        for b, delta in (((1,), (6,)), ((7,), (8,))):
            for start in ((s,) for s in range(14)):
                for delay, pairs in successor_pair_layers(moduli, start, b, delta, 14):
                    self.assertEqual(two_coloring(pairs) is not None, delay <= 6)
        # Contrast: +1/+2 mod 14 has delta=1 of even order 14 and stays separable.
        self.assertIsNone(first_failure_delay(moduli, (0,), (1,), (1,), 16))

        # Online delay-6 decoding using only the bipartite coloring anchored at t - 6.
        start, b, delta = (3,), (1,), (6,)
        cache = {}
        for word in product(((1,), (7,)), repeat=8):
            actual = start
            decoded = [start]
            for t, move in enumerate(word, 1):
                actual = add(moduli, actual, move)
                anchor = decoded[max(0, t - 6)]
                lag = t - max(0, t - 6)
                key = (anchor, lag)
                if key not in cache:
                    cache[key] = two_coloring(successor_pairs(moduli, anchor, b, delta, lag))
                coloring = cache[key]
                bit = coloring[actual]
                cand = add(moduli, decoded[-1], (1,))
                decoded.append(cand if coloring[cand] == bit else add(moduli, decoded[-1], (7,)))
                self.assertEqual(decoded[-1], actual)

    def test_explicit_colliding_paths_for_odd_order(self):
        cases = [
            ((3,), (1,), (2,), (1,)),
            ((3, 3), (1, 2), (2, 1), (1, 2)),
            ((5,), (2,), (3,), (2,)),
            ((14,), (5,), (1,), (6,)),
            ((14,), (5,), (7,), (8,)),
            ((9,), (4,), (2,), (1,)),
        ]
        for moduli, start, b, delta in cases:
            k = element_order(moduli, delta)
            self.assertEqual(k % 2, 1)
            b_delta = add(moduli, b, delta)
            base_k = add(moduli, start, scale(moduli, k, b))
            cycle = [add(moduli, base_k, scale(moduli, j, delta)) for j in range(k)]
            self.assertEqual(len(set(cycle)), k)

            # Verify every binary sensor on the odd cycle yields a colliding swap on moves k vs k+1.
            for mask in range(1 << k):
                sensor = {v: (mask >> i) & 1 for i, v in enumerate(cycle)}
                index = next(
                    j for j in range(k) if sensor[cycle[j]] == sensor[cycle[(j + 1) % k]]
                )
                moves_a, moves_b, path_a, path_b = colliding_paths(
                    moduli, start, b, delta, index
                )
                self.assertEqual(len(moves_a), k + 1)
                self.assertEqual(moves_a[: k - 1], moves_b[: k - 1])
                self.assertEqual(moves_a[k - 1 :], (b, b_delta))
                self.assertEqual(moves_b[k - 1 :], (b_delta, b))
                self.assertEqual(path_a[:k], path_b[:k])
                self.assertNotEqual(path_a[k], path_b[k])
                self.assertEqual(sensor[path_a[k]], sensor[path_b[k]])
                self.assertEqual(path_a[k + 1], path_b[k + 1])

        # Larger odd order k = 15 in Z/3Z x Z/5Z: verify sampled sensors and full bitstreams.
        moduli, start, b, delta = (3, 5), (1, 2), (2, 3), (1, 1)
        k = element_order(moduli, delta)
        self.assertEqual(k, 15)
        base_k = add(moduli, start, scale(moduli, k, b))
        cycle = [add(moduli, base_k, scale(moduli, j, delta)) for j in range(k)]
        rng = Random(1515)
        for _ in range(32):
            sensor = {x: rng.randrange(2) for x in product(range(3), range(5))}
            other_sensors = [
                {x: rng.randrange(2) for x in product(range(3), range(5))}
                for _ in range(k + 1)
            ]
            other_sensors[k - 1] = sensor
            index = next(
                j for j in range(k) if sensor[cycle[j]] == sensor[cycle[(j + 1) % k]]
            )
            moves_a, moves_b, path_a, path_b = colliding_paths(moduli, start, b, delta, index)
            self.assertNotEqual(moves_a, moves_b)
            self.assertEqual(path_a[:k], path_b[:k])
            self.assertNotEqual(path_a[k], path_b[k])
            self.assertEqual(path_a[k + 1], path_b[k + 1])
            bits_a = [s[x] for s, x in zip(other_sensors, path_a[1:])]
            bits_b = [s[x] for s, x in zip(other_sensors, path_b[1:])]
            self.assertEqual(bits_a, bits_b)

    def test_moving_coordinate(self):
        rng = Random(726)
        length = 128
        moduli = tuple(2*i+3 for i in range(length+1))
        start = tuple(rng.randrange(m) for m in moduli)
        drift = tuple(rng.randrange(m) for m in moduli)
        for word in ([0]*length, [1]*length, rng.choices((0, 1), k=length)):
            state = start
            last = 0
            recovered = []
            for t, bit in enumerate(word, 1):
                state = add(moduli, state, tuple(x+bit for x in drift))
                parity = ((state[t]-start[t]-t*drift[t]) % moduli[t]) % 2
                recovered.append(parity ^ last)
                last = parity
            self.assertEqual(recovered, word)
