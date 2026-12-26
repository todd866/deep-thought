"""Event clocks and reconstruction without timestamps."""
from itertools import product
import unittest

from atlas.test_pulse_echo import orbit, path
from atlas.test_pulse_relay import relay_step
from atlas.test_pulse_train import complement
from atlas.wire_clock import phase_eight
from atlas.wire_events import arrivals, horizon, recover_cycle


def prefix(cycle, size):
    return tuple(cycle[i % len(cycle)] for i in range(size))


def band(n, b):
    return (0,)*b + (1,)*(2*n-b)


class WireEventsTests(unittest.TestCase):
    def test_four_slot_example(self):
        first_seven = "1101 1011 0111 1111 1110 1101 1011"
        for raw, eighth in (("11011111", "0111"), ("11011110", "0110")):
            word = tuple(map(int, raw))
            events = prefix(arrivals(word, 4), 8)
            strings = ["".join(map(str, v)) for v in events]
            self.assertEqual(strings, first_seven.split()+[eighth])
            self.assertEqual(recover_cycle(4, events), word)

    def test_event_count_obstructions(self):
        for n in (4, 12, 20, 28):
            self.assertEqual(arrivals(band(n, 1), 1), ((0,), (1,)))
            for k in range(2, 2*n-1):
                for b in (1, 2):
                    self.assertEqual(len(arrivals(band(n, b), k)), k+b)
            self.assertEqual(len(arrivals(band(n, 1), 2*n-1)), 2*n)

    def test_no_subhalf_reader_even_with_an_infinite_record(self):
        for n in (2, 3, 4, 12, 20, 28):
            for k in range(1, n):
                a, b = band(n, n), band(n, n-1)
                # Start at the arrival of the first all-zero view.
                self.assertEqual(arrivals(a, k), arrivals(b, k))
                self.assertNotEqual(a, b)

    def test_every_legal_arrival_through_five_slots(self):
        for n in range(2, 6):
            for pairs in product(((1, 0), (0, 1), (1, 1)), repeat=n):
                a, b = zip(*pairs)
                w = a+b
                for k in range(n, 2*n+1):
                    windows = [(w+w)[i:i+k] for i in range(2*n)]
                    if windows[-1] == windows[0]:
                        continue
                    record = tuple(v for i, v in enumerate(windows)
                                   if v != windows[i-1])
                    seen = prefix(record, horizon(n, k))
                    self.assertEqual(recover_cycle(n, seen), w)

    def test_last_ambiguous_records_are_indexed_by_divisors(self):
        # Group raw histories by matching reads, independently of the decoder.
        for n in range(2, 8):
            for k in range(n, 2*n-1):
                size = 2*n-k-1
                groups = {}
                for pairs in product(((1, 0), (0, 1), (1, 1)), repeat=n):
                    a, b = zip(*pairs)
                    w = a+b
                    if w[:k] == (w[-1],)+w[:k-1]:
                        continue
                    key = prefix(arrivals(w, k), 2*size+1)
                    groups.setdefault(key, set()).add(w)
                found = {frozenset(v) for v in groups.values() if len(v) > 1}
                expected = set()
                for d in range(1, size+1):
                    if size % d == 0:
                        x = ((1,)*(d-1)+(0,))*(size//d)
                        pair = [x+(1,)*k+(bit,) for bit in (0, 1)]
                        expected.add(frozenset(pair))
                        for bit, w in enumerate(pair):
                            self.assertEqual(len(arrivals(w, k)), 2*n-bit*d)
                self.assertEqual(found, expected)

    def test_four_possible_waits_on_the_28_slot_wire(self):
        prefixes = set()
        for d in (1, 3, 9, 27):
            x = ((1,)*(d-1)+(0,))*(27//d)
            a, b = (x+(1,)*28+(bit,) for bit in (0, 1))
            u, v = arrivals(a, 28), arrivals(b, 28)
            self.assertEqual((len(u), len(v)), (56, 56-d))
            self.assertEqual(u[:-1], prefix(v, 55))
            self.assertNotEqual(u[-1], prefix(v, 56)[-1])
            self.assertEqual(recover_cycle(28, u), a)
            self.assertEqual(recover_cycle(28, prefix(v, 56)), b)
            prefixes.add(u[:-1])
        self.assertEqual(len(prefixes), 4)

    def test_sharp_horizon_for_every_width(self):
        for n in (2, 3, 4, 5, 12, 20, 28):
            for k in range(n, 2*n):
                s = 2*n-k-1
                a = tuple(int(t != max(0, s-1)) for t in range(2*n))
                b = a[:-1] + (0,)
                size = horizon(n, k)
                u, v = (prefix(arrivals(w, k), size) for w in (a, b))
                self.assertEqual(u[:-1], v[:-1])
                self.assertNotEqual(u[-1], v[-1])
                self.assertEqual(recover_cycle(n, u), a)
                self.assertEqual(recover_cycle(n, v), b)

    def test_actual_wire_views_in_packet_order(self):
        for depth in range(1, 5):
            n = 4*(2*depth+3)
            states = orbit(path(depth), (0,)*(depth+1), 2*n+1)
            for marks in ((1,)+(0,)*(2*n-1), (1,)*(n-1)+(0,)*(n+1),
                          (1,)*n+(0,)*n,
                          tuple((i*7+i//3) % 11 < 4 for i in range(2*n))):
                rows = [[None]*n, [None]*n]
                raw = []
                for t in range(9*n):
                    state = states[t % (2*n)]
                    near = (state[0][0], state[1][0])
                    far = (state[0][-1], state[1][-1])
                    if t < len(marks) and marks[t]:
                        near = complement(near)
                    rows = relay_step(rows, (near, far))
                    if t >= 3*n:
                        raw.append(tuple(int(x is not None) for x in reversed(rows[0])))
                events = [i for i in range(1, len(raw)) if raw[i] != raw[i-1]]
                if marks == (1,)*n+(0,)*n:
                    self.assertFalse(events)
                    continue
                self.assertGreaterEqual(len(events), 2*n)
                w = recover_cycle(n, [raw[i] for i in events[:2*n]])
                start = events[0]
                self.assertEqual(w, tuple(v[0] for v in raw[start:start+2*n]))
                for t in events[1:5]:
                    actual = tuple(v[0] for v in raw[t:t+2*n])
                    self.assertEqual(phase_eight(actual), (phase_eight(w)+t-start) % 8)

    def test_invalid_and_frozen(self):
        self.assertEqual(arrivals((1,)*8, 4), ())
        for k in (0, 9):
            with self.assertRaises(ValueError):
                arrivals(band(4, 1), k)
        valid = prefix(arrivals(band(4, 1), 4), 8)
        for bad in ((), valid[:-1], valid+((2,)*4,), valid+((1,),),
                    ((1,)*4,)*8, ((0,)*4,)*8, valid+(valid[-1],)):
            with self.assertRaises(ValueError):
                recover_cycle(4, bad)
        with self.assertRaises(ValueError):
            recover_cycle(4, ((1, 0, 1),)*8)
