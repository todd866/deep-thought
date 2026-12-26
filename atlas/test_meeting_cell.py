from collections import Counter
from fractions import Fraction
import itertools
import unittest

ALL_TRIPLES = tuple(itertools.product((0, 1), repeat=3))
STEPS_3D = (
    (1, 0, 0),
    (-1, 0, 0),
    (0, 1, 0),
    (0, -1, 0),
    (0, 0, 1),
    (0, 0, -1),
)
ORIGIN = (0, 0, 0)


def encode_triple(a, b, c):
    return (a, b, c ^ (a & b))


decode_triple = encode_triple  # Toffoli is its own inverse.


def visit(memory, stream, site, incoming_bit):
    physical = memory.get(site, (0, 0, 0))
    logical = list(decode_triple(*physical))
    outgoing_bit = logical[stream]
    logical[stream] = incoming_bit
    memory[site] = encode_triple(*logical)
    return outgoing_bit


def all_interleavings(lengths):
    remaining = list(lengths)
    order = []

    def backtrack():
        if not any(remaining):
            yield tuple(order)
            return
        for stream in range(len(remaining)):
            if remaining[stream]:
                remaining[stream] -= 1
                order.append(stream)
                yield from backtrack()
                order.pop()
                remaining[stream] += 1

    yield from backtrack()


def enumerate_walks_3d(steps):
    walks = []
    for deltas in itertools.product(STEPS_3D, repeat=steps):
        x = y = z = 0
        path = [ORIGIN]
        for dx, dy, dz in deltas:
            x += dx
            y += dy
            z += dz
            path.append((x, y, z))
        walks.append(tuple(path))
    return walks


def walk_probabilities(walks, steps):
    n = len(walks)
    hit_counts = Counter()
    tick_counts = [Counter() for _ in range(steps + 1)]
    for path in walks:
        for site in set(path):
            hit_counts[site] += 1
        for tick, site in enumerate(path):
            tick_counts[tick][site] += 1
    hit_probs = {site: Fraction(count, n) for site, count in hit_counts.items()}
    tick_probs = [
        {site: Fraction(count, n) for site, count in counts.items()}
        for counts in tick_counts
    ]
    return hit_probs, tick_probs


class ReversibleSharedRecordingTests(unittest.TestCase):
    def test_all_partial_assignments_distinguished_by_continuations(self):
        # Overwrite the other two ports with 1. These three probes
        # distinguish every incomplete/complete state, even with one output.
        trits = tuple(itertools.product((None, 0, 1), repeat=3))
        signatures = set()
        for state in trits:
            signature = []
            for i in range(3):
                x = [1, 1, 1]
                x[i] = state[i]
                signature.append(None if None in x else encode_triple(*x)[2])
            signatures.add(tuple(signature))
        self.assertEqual(len(signatures), 27)

    def test_prepared_visits_and_reversed_writes(self):
        for ports in itertools.product(range(3), repeat=4):
            for data in itertools.product((0, 1), repeat=4):
                cell = [None] * 3
                spent = []
                for k, (i, bit) in enumerate(zip(ports, data)):
                    spent.append(cell[i])
                    cell[i] = bit
                    self.assertEqual(spent[-1] is None, i not in ports[:k])
                    self.assertEqual(None not in cell, len(set(ports[:k + 1])) == 3)
                for i, old, sent in reversed(list(zip(ports, spent, data))):
                    self.assertEqual(cell[i], sent)
                    cell[i] = old
                self.assertEqual(cell, [None] * 3)

    def test_encoding_is_involution_bijection(self):
        encoded = [encode_triple(*triple) for triple in ALL_TRIPLES]
        self.assertEqual(len(set(encoded)), 8)
        for triple, physical in zip(ALL_TRIPLES, encoded):
            a, b, c = triple
            self.assertEqual(physical, (a, b, c ^ (a & b)))
            self.assertEqual(decode_triple(*physical), triple)
            self.assertEqual(encode_triple(*physical), triple)

    def test_all_interleavings_invariance_and_reversibility(self):
        s0, s1, s2, s3 = (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)
        initial_logical = {
            s0: (1, 1, 0),
            s1: (0, 1, 1),
            s2: (1, 0, 1),
            s3: (1, 1, 1),
        }
        initial_mem = {
            site: encode_triple(*triple) for site, triple in initial_logical.items()
        }
        routes = (
            ((s0, 0), (s1, 1), (s0, 1)),  # stream A: revisits shared s0
            ((s0, 0), (s2, 1), (s0, 1)),  # stream B: revisits shared s0
            ((s1, 0), (s0, 1)),           # stream C: shares s1 and s0
        )
        expected_final_logical = {
            s0: (1, 1, 1),  # last payloads A=1, B=1, C=1
            s1: (1, 1, 0),  # last payloads A=1, C=0; B keeps initial 1
            s2: (1, 1, 1),  # last payload B=1; A, C keep initial (1, 1)
            s3: (1, 1, 1),  # untouched occupied site
        }
        expected_final_mem = {
            site: encode_triple(*triple)
            for site, triple in expected_final_logical.items()
        }
        expected_spent_by_stream = (
            ((s0, 1), (s1, 0), (s0, 0)),
            ((s0, 1), (s2, 0), (s0, 0)),
            ((s1, 1), (s0, 0)),
        )

        lengths = tuple(len(r) for r in routes)
        expected_count = 560  # 8! / (3! 3! 2!)
        count = 0

        for order in all_interleavings(lengths):
            count += 1
            memory = dict(initial_mem)
            cursors = [0, 0, 0]
            sent = []
            spent = []
            spent_by_stream = [[], [], []]

            for stream in order:
                site, bit = routes[stream][cursors[stream]]
                cursors[stream] += 1
                out_bit = visit(memory, stream, site, bit)
                sent.append((stream, site, bit))
                spent.append((stream, site, out_bit))
                spent_by_stream[stream].append((site, out_bit))

            self.assertEqual(memory, expected_final_mem)
            self.assertEqual(decode_triple(*memory[s0]), (1, 1, 1))
            self.assertEqual(decode_triple(*memory[s1]), (1, 1, 0))
            self.assertEqual(
                tuple(tuple(seq) for seq in spent_by_stream),
                expected_spent_by_stream,
            )

            recovered_rev = []
            for stream, site, out_bit in reversed(spent):
                in_bit = visit(memory, stream, site, out_bit)
                recovered_rev.append((stream, site, in_bit))

            self.assertEqual(memory, initial_mem)
            self.assertEqual(list(reversed(recovered_rev)), sent)

        self.assertEqual(count, expected_count)

        # Because streams commute, stream-by-stream reversal also restores state and inputs.
        memory = dict(expected_final_mem)
        for stream in (2, 1, 0):
            recovered_stream = []
            for site, out_bit in reversed(expected_spent_by_stream[stream]):
                in_bit = visit(memory, stream, site, out_bit)
                recovered_stream.append((site, in_bit))
            self.assertEqual(tuple(reversed(recovered_stream)), routes[stream])
        self.assertEqual(memory, initial_mem)

    def test_fair_random_hides_visit_coverage(self):
        uniform = {triple: Fraction(1, 8) for triple in ALL_TRIPLES}
        subsets = [
            subset
            for r in range(4)
            for subset in itertools.combinations((0, 1, 2), r)
        ]
        self.assertEqual(len(subsets), 8)

        for subset in subsets + [(0, 0), (0, 1, 0), (0, 1, 2, 0)]:
            counts = Counter()
            total = 0
            for init_phys in ALL_TRIPLES:
                for payloads in itertools.product((0, 1), repeat=len(subset)):
                    memory = {ORIGIN: init_phys}
                    for stream, bit in zip(subset, payloads):
                        visit(memory, stream, ORIGIN, bit)
                    counts[memory[ORIGIN]] += 1
                    total += 1
            dist = {triple: Fraction(counts[triple], total) for triple in ALL_TRIPLES}
            self.assertEqual(dist, uniform)

        # Negative control: a fixed initial cell gives eight different laws, with overlapping support.
        fixed_dists = set()
        for subset in subsets:
            counts = Counter()
            total = 0
            for payloads in itertools.product((0, 1), repeat=len(subset)):
                memory = {ORIGIN: (0, 0, 0)}
                for stream, bit in zip(subset, payloads):
                    visit(memory, stream, ORIGIN, bit)
                counts[memory[ORIGIN]] += 1
                total += 1
            dist = tuple(
                (triple, Fraction(counts[triple], total)) for triple in ALL_TRIPLES
            )
            fixed_dists.add(dist)
        self.assertEqual(len(fixed_dists), 8)

    def test_exhaustive_short_walk_triples_match_sum_of_cubes(self):
        walks = enumerate_walks_3d(2)
        hits, ticks = walk_probabilities(walks, 2)
        distinct = simultaneous = 0
        for x, y, z in itertools.product(walks, repeat=3):
            distinct += len(set(x).intersection(y, z))
            simultaneous += sum(a == b == c for a, b, c in zip(x, y, z))
        self.assertEqual(Fraction(distinct, 36**3), sum(p**3 for p in hits.values()))
        self.assertEqual(Fraction(simultaneous, 36**3),
                         sum(p**3 for tick in ticks for p in tick.values()))

    def test_walk_shared_sites_through_4_steps_vs_same_tick(self):
        shared = {}
        same_tick = {}
        shared_non_origin = {}
        same_tick_non_origin = {}

        for steps in (1, 2, 3, 4):
            walks = enumerate_walks_3d(steps)
            self.assertEqual(len(walks), 6**steps)
            hit_probs, tick_probs = walk_probabilities(walks, steps)

            for probs in tick_probs:
                self.assertEqual(sum(probs.values()), 1)

            shared[steps] = sum(p**3 for p in hit_probs.values())
            same_tick[steps] = sum(
                q**3 for probs in tick_probs for q in probs.values()
            )
            shared_non_origin[steps] = sum(
                p**3 for site, p in hit_probs.items() if site != ORIGIN
            )
            same_tick_non_origin[steps] = sum(
                q**3
                for probs in tick_probs[1:]
                for site, q in probs.items()
                if site != ORIGIN
            )

            if steps == 3:
                neighbor = (1, 0, 0)
                self.assertEqual(hit_probs[neighbor], Fraction(5, 24))
                self.assertEqual(tick_probs[1][neighbor], Fraction(1, 6))
                self.assertEqual(tick_probs[3][neighbor], Fraction(5, 72))

        self.assertEqual(shared[1], Fraction(37, 36))
        self.assertEqual(shared[1], same_tick[1])
        self.assertEqual(shared_non_origin[1], same_tick_non_origin[1])

        # At T=2, simultaneous returns to origin at t=2 inflate same-tick count
        # above distinct shared sites, while non-origin expectations still match.
        self.assertEqual(shared[2], Fraction(8009, 7776))
        self.assertEqual(same_tick[2], Fraction(8045, 7776))
        self.assertLess(shared[2], same_tick[2])
        self.assertEqual(shared_non_origin[2], same_tick_non_origin[2])

        # At T=3,4, asynchronous visits (neighbors at t=1,3; L1=2 sites at t=2,4)
        # push distinct shared sites strictly above same-tick coincidences.
        self.assertEqual(shared[3] - same_tick[3], Fraction(617, 31104))
        self.assertEqual(
            shared_non_origin[3] - same_tick_non_origin[3], Fraction(761, 31104)
        )
        self.assertGreater(shared[3], same_tick[3])
        self.assertGreater(shared[4], same_tick[4])
        self.assertGreater(
            shared_non_origin[4] - same_tick_non_origin[4],
            shared_non_origin[3] - same_tick_non_origin[3],
        )
        self.assertTrue(shared[1] < shared[2] < shared[3] < shared[4])


if __name__ == "__main__":
    unittest.main()
