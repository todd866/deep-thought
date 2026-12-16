"""Independent brute-force tests for array_memory."""
import itertools
import json
from pathlib import Path
import subprocess
import sys
import unittest

if __package__:
    from . import array_memory
else:
    import array_memory


def tick(state, n):
    u, v = state[:n], state[n:]
    return v + [u[(j - 1) % n] ^ v[(j - 1) % n] for j in range(n)]


def burst(a, n, quiet):
    state = [0] * n + [a[(j - 1) % n] for j in range(n)]
    for _ in range(quiet):
        state = tick(state, n)
    return state


def brute_kernel(n, quiet, site):
    observed = lambda state: tuple(state[:site] + state[site + 1:n] +
                                   state[n:n + site] + state[n + site + 1:])
    zero = [0] * (2 * n)
    return [list(a) for a in itertools.product((0, 1), repeat=n)
            if observed(burst(a, n, quiet)) == observed(zero)]


def span_size(vectors):
    reachable = {0}
    for vector in vectors:
        mask = sum(bit << i for i, bit in enumerate(vector))
        reachable |= {old ^ mask for old in reachable}
    return (len(reachable)).bit_length() - 1


class ArrayMemoryTests(unittest.TestCase):
    def test_kernel_matches_exhaustive_bursts(self):
        for n in range(1, 6):
            for quiet in range(2 * n + 1):
                for site in range(n):
                    report = array_memory.audit({"n": n, "quiet": quiet, "site": site})
                    kernel = brute_kernel(n, quiet, site)
                    self.assertEqual(report["silent_dimension"],
                                     (len(kernel)).bit_length() - 1)
                    for vector in report["silent_basis"]:
                        self.assertIn(vector, kernel)
                    self.assertEqual(report["own_bit_recoverable"],
                                     all(not a[site] for a in kernel))
                    self.assertEqual(report["whole_vector_recoverable"], len(kernel) == 1)

    def test_flip_span_against_independent_orbit(self):
        for n in range(1, 8):
            for site in range(n):
                state = [0] * (2 * n)
                state[n + site] = 1
                vectors = []
                expected = [0]
                for _ in range(2 * n):
                    vectors.append(state)
                    expected.append(span_size(vectors))
                    state = tick(state, n)
                report = array_memory.audit({"n": n, "quiet": 0, "site": site})
                self.assertEqual(report["flip_span_ranks"], expected)

    def test_readout_by_exhaustive_initial_states(self):
        for n in range(1, 6):
            for site in range(n):
                histories = [set() for _ in range(2 * n + 1)]
                even = [set() for _ in range(2 * n + 1)]
                for initial in itertools.product((0, 1), repeat=2 * n):
                    state, history = list(initial), []
                    for _ in range(4 * n):
                        state = tick(state, n)
                        history.append(state[n + site])
                    for length in range(2 * n + 1):
                        histories[length].add(tuple(history[:length]))
                        even[length].add(tuple(history[1:2 * length:2]))
                for stride, records in ((1, histories), (2, even)):
                    report = array_memory.audit({"n": n, "quiet": 0, "site": site,
                                                 "stride": stride})
                    self.assertEqual([1 << rank for rank in report["readout_ranks"]],
                                     [len(words) for words in records])
                    self.assertEqual(report["flip_span_ranks"], list(range(2 * n + 1)))

    def test_validation_and_cli(self):
        for data in ({}, {"n": 2, "quiet": 0, "site": 2},
                     {"n": True, "quiet": 0, "site": 0},
                     {"n": 2, "quiet": -1, "site": 0},
                     {"n": 2, "quiet": 0, "site": 0, "stride": 0},
                     {"n": 2, "quiet": array_memory.MAX_QUIET + 1, "site": 0}):
            with self.assertRaises(ValueError):
                array_memory.audit(data)
        cli = Path(__file__).with_name("array_memory.py")
        proc = subprocess.run([sys.executable, "-B", str(cli)],
                              input=json.dumps({"n": 2, "quiet": 1, "site": 0}),
                              text=True, capture_output=True, check=False)
        self.assertEqual(proc.returncode, 0)
        self.assertEqual(json.loads(proc.stdout)["status"], "ok")

    def test_equal_budgets_with_different_spacing(self):
        for n in (3, 4, 5, 6):
            report = array_memory.audit({"n": n, "quiet": 100000, "site": 1,
                                         "stride": 2})
            limit = n if n % 2 == 0 else 2 * n
            self.assertEqual(report["readout_ranks"],
                             [min(t, limit) for t in range(2 * n + 1)])
            self.assertEqual(report["readout_full"], n % 2 == 1)

    def test_spatial_repair_and_a_failed_extension(self):
        for n in range(1, 13):
            for stride in (1, 2, 4, 8, 16, 32, 64):
                report = array_memory.audit({"n": n, "site": n-1, "quiet": 1,
                                             "stride": stride})
                length = report["panel_frames"]
                self.assertEqual(length * len(report["panel_sites"]), 2 * n)
                self.assertEqual(report["panel_rank"], 2 * n)
                self.assertEqual(report["mobile_ranks"], list(range(2 * n + 1)))
                self.assertEqual(report["readout_ranks"][-1], length)
                mate = report["readout_mate_of_zero"]
                if mate is not None:
                    self.assertTrue(any(mate))
                    state = mate
                    for _ in range(2 * n):
                        for _ in range(stride):
                            state = tick(state, n)
                        self.assertEqual(state[2 * n - 1], 0)
        failure = array_memory.audit({"n": 2, "site": 0, "quiet": 0, "stride": 3})
        self.assertEqual(failure["panel_sites"], [0])
        self.assertEqual(failure["panel_rank"], 2)
        self.assertEqual(failure["readout_ranks"][-1], 2)

    def test_moving_one_site_preserves_the_schedule(self):
        # Exhaustive counts without linear algebra. Four samples, move, four more.
        fixed, moved = set(), set()
        for initial in itertools.product((0, 1), repeat=8):
            state = list(initial)
            a, b = [], []
            for frame in range(8):
                state = tick(tick(state, 4), 4)
                a.append(state[4])
                b.append(state[4 + frame // 4])
            fixed.add(tuple(a))
            moved.add(tuple(b))
        self.assertEqual((len(fixed), len(moved)), (16, 256))

    def test_one_erasure_can_spare_only_the_target(self):
        for t, own, all_bits in [(0, True, False), (1, True, True), (4, False, False)]:
            report = array_memory.audit({"n": 2, "quiet": t, "site": 0})
            self.assertEqual(report["own_bit_recoverable"], own)
            self.assertEqual(report["whole_vector_recoverable"], all_bits)
            if not all_bits:
                other = report["collision"]["other"]
                self.assertTrue(any(other))
                self.assertIn(other, brute_kernel(2, t, 0))
                self.assertEqual(not other[0], own)


if __name__ == "__main__":
    unittest.main()
