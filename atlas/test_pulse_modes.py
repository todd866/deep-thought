"""Measure launch parities on raw cycles without consulting their time index."""
from itertools import product
import unittest

from atlas.test_pulse_echo import orbit, path


def sign(bits, mask):
    return (-1) ** sum(bits[i] for i in mask)


def launches(states):
    """On a path only the near site repeats at a launch."""
    for old, now in states:
        if None in old or None in now:
            continue
        if old[0] == now[0] and all(x != y for x, y in zip(old[1:], now[1:])):
            yield now


def masks_in(size):
    for flags in product((0, 1), repeat=size):
        yield tuple(i for i, selected in enumerate(flags) if selected)


def response(readings, mask):
    total = sum(sign(bits, mask) for bits in readings)
    assert total % 2 == 0
    return total // 2


class PulseModeTests(unittest.TestCase):
    def test_exact_modes_on_small_paths(self):
        for size in range(2, 7):
            depth = size - 1
            allowed = set(masks_in(size))
            for bits in product((0, 1), repeat=size):
                states = orbit(path(depth), bits, 4 * (2 * depth + 3))[:-1]
                labels = list(launches(states))
                backwards = list(launches((pair[1], pair[0]) for pair in reversed(states)))
                self.assertEqual(len(labels), 2)
                self.assertEqual(len(backwards), 2)
                self.assertCountEqual(labels, launches(states[3:] + states[:3]))
                for mask in tuple(allowed):
                    value = response(labels, mask)
                    if (value != sign(bits, mask)
                            or value != sign(tuple(1-x for x in bits), mask)
                            or response(backwards, mask) != -value):
                        allowed.remove(mask)
            expected = {m for m in masks_in(size) if 0 in m and depth in m and len(m) % 2 == 0}
            self.assertEqual(allowed, expected)

    def test_four_site_spectrum(self):
        values = {}
        for bits in product((0, 1), repeat=4):
            readings = list(launches(orbit(path(3), bits, 36)[:-1]))
            values[bits] = 3 * response(readings, (0, 3)) - response(readings, (0, 1, 2, 3))
        spectrum = {m: sum(sign(x, m)*v for x, v in values.items()) for m in masks_in(4)}
        self.assertEqual({m: v for m, v in spectrum.items() if v},
                         {(0, 3): 48, (0, 1, 2, 3): -16})


if __name__ == "__main__":
    unittest.main()
