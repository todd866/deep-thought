"""Ground truth comes from raw overlapping rows and measured gaps."""
from itertools import product
import unittest

from atlas.wire_reversible import history, raw_step, required_taps, reversible_step, sense


def words(n):
    for pairs in product(((0, 1), (1, 0), (1, 1)), repeat=n):
        a, b = zip(*pairs)
        if not all(a+b):
            yield a+b


def truth(w, k):
    # Start with the current row at raw clock zero, before shifting.
    m = len(w)
    lag = m-k
    rows = [(w+w)[i:i+k] for i in range(m)]
    pulse = rows[lag] != rows[lag-1]
    pause = None
    if all(rows[0]) and rows[1] != rows[0]:
        # Walk back over actual repeats until reaching the first full row.
        pause = 0
        while rows[-pause-1] == rows[0]:
            pause += 1
    # The reversible flag flips exactly on entry and on delivery.
    trigger = pulse if all(rows[lag]) else pause is not None
    return pulse, pause, trigger


class WireReversibleTests(unittest.TestCase):
    def test_cold_start_without_a_change_detector(self):
        for n in range(2, 6):
            for w in words(n):
                for k in range(n, 2*n-1):
                    lag = 2*n-k
                    flag = False
                    for t in range(2*n+lag):
                        r = t % (2*n)
                        word = w[r:]+w[:r]
                        pulse, wait, _ = truth(word, k)
                        flag, seen, report = raw_step(n, k, flag, word[lag:])
                        if t:
                            self.assertEqual(seen, pulse)
                        if t >= lag:
                            self.assertEqual(report, wait)

    def test_exact_sensor_sets_even_with_arbitrary_decoding(self):
        for n in range(2, 6):
            for k in range(n, 2*n-1):
                lag = 2*n-k
                cases = [(w, truth(w, k)) for w in words(n)]
                pulse, wait, both = required_taps(n, k)
                for mask in range(1 << lag):
                    taps = {j for j in range(lag) if mask & (1 << j)}
                    observations = {}
                    possible = [True, True, True]
                    for w, actual in cases:
                        key = (w[lag:], tuple(w[j] for j in sorted(taps)))
                        old = observations.setdefault(key, actual)
                        for j in range(3):
                            if old[j] != actual[j]:
                                possible[j] = False
                    # Check whether *any* function fits all of the data.
                    self.assertEqual(possible, [pulse <= taps, wait <= taps, both <= taps])
                    for w, actual in cases:
                        out = sense(w, k, taps)
                        for j in range(3):
                            if possible[j]:
                                self.assertEqual(out[j], actual[j])

    def test_reversible_extension_on_both_initial_flags(self):
        for n in range(2, 6):
            for k in range(n, 2*n-1):
                for w in words(n):
                    h = history(w, k)
                    for flag in (True, False):
                        v, b = reversible_step(w, k, flag)
                        self.assertEqual((w, flag), reversible_step(v, k, b, reverse=True))
                        self.assertEqual(w[1:]+w[:1], v)
                        self.assertEqual(flag == h, b == history(v, k))
                        if flag == h:
                            self.assertEqual(raw_step(n, k, flag, w[-k:]), (b,)+truth(w, k)[:2])

    def test_all_two_state_reversible_readers_revisit_a_mistake(self):
        # Two wires with the same visible 01 but different report status.
        # Exhaust every choice of toggle at each row and blank output bit.
        w, v = (1, 1, 0, 1), (1, 0, 0, 1)
        self.assertEqual(w[-2:], v[-2:])
        self.assertNotEqual(truth(w, 2)[1], truth(v, 2)[1])
        for step in product((0, 1), repeat=4):
            for reports_at_blank in (True, False):
                raw = v if reports_at_blank else w
                want = truth(raw, 2)[1] is not None
                self.assertNotEqual(want, reports_at_blank)
                state = 0
                for _ in range(5):
                    for _ in range(8):
                        state ^= step[2*raw[-2]+raw[-1]]
                        raw = raw[1:]+raw[:1]
                    self.assertEqual(state, 0)
                    self.assertNotEqual(truth(raw, 2)[1] is not None, reports_at_blank)

    def test_boundary_and_physical_sizes(self):
        self.assertEqual(required_taps(3, 4), ({1}, {0}, {0, 1}))
        self.assertEqual(required_taps(28, 28), ({27}, set(range(1, 28)), set(range(1, 28))))
        for n in (20, 28, 44):
            for k in range(n, 2*n-1):
                _, _, support = required_taps(n, k)
                for d in range(2*n-k):
                    # Last full view starts at zero, d extra shifts behind it.
                    w = (1,)*k + (0,)*(2*n-k-d) + (1,)*d
                    self.assertEqual(sense(w, k, support), (True, d, True))

    def test_sharp_repair_time(self):
        for n in (*range(2, 7), 20, 28, 44):
            for k in range(n, 2*n-1):
                q = 2*k-2*n
                # First vacancy at the trigger on update k. Earlier
                # rows each contain a vacancy away from that trigger.
                vacant = {(q+k-1) % (2*n)}
                if q:
                    vacant.add(q-1)
                worst = tuple(int(i not in vacant) for i in range(2*n))
                cases = words(n) if n <= 6 else ()
                for w in (worst, *cases):
                    flags = (False, True)
                    for j in range(k):
                        row = (w+w)[j:j+k]
                        flags = tuple(raw_step(n, k, b, row)[0] for b in flags)
                        if flags[0] == flags[1]:
                            break
                    self.assertEqual(flags[0], flags[1])
                    if w == worst:
                        self.assertEqual(j+1, k)

    def test_wrong_flag_on_packet_trajectories(self):
        from atlas.test_pulse_occupancy import relay_window
        count = 0
        for depth in range(1, 6):
            n = 4*(2*depth+3)
            start = 2*n+(depth+1)//2-1
            worst = 0
            for marks in ((1,)*(n-1)+(0,)*(n+1), (0,)*(2*n),
                          tuple((7*t+t//3) % 11 < 4 for t in range(2*n))):
                _, packets = relay_window(depth, marks, 5*n)
                base = tuple(int(p[0] is not None) for p in packets[start:start+2*n])
                for offset in range(2*n):
                    w = base[offset:]+base[:offset]
                    latch = rev = not history(w, n)
                    first = None
                    for t in range(2*n):
                        latch = raw_step(n, n, latch, w[-n:])[0]
                        w, rev = reversible_step(w, n, rev)
                        correct = history(w, n)
                        self.assertNotEqual(rev, correct)
                        if first is None and latch == correct:
                            first = t+1
                        if first is not None:
                            self.assertEqual(latch, correct)
                    self.assertIsNotNone(first)
                    worst = max(worst, first)
                    count += 1
            self.assertEqual(worst, n)
        self.assertEqual(count, 1080)

    def test_invalid_sources_and_taps(self):
        for w in ((1,)*8, (0, 1)*4, (1, 0, 1)):
            with self.assertRaises(ValueError):
                history(w, 4)
        with self.assertRaises(ValueError):
            sense((0, 1, 1, 1), 2, {2})
        with self.assertRaises(ValueError):
            required_taps(4, 7)
        with self.assertRaises(ValueError):
            reversible_step((0, 1, 1, 1), 2, 1)
