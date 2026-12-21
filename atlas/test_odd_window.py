"""Odd-period window reader: error parity tracks initial data parity."""
import unittest
from itertools import product


def _n(bits):
    return 2 * (len(bits) - 1) + 1


def apply_p(state):
    phase, bits = state
    return (phase + 1) % _n(bits), bits


def apply_t(state):
    phase, bits = state
    idx = phase // 2
    lst = list(bits)
    lst[idx] ^= 1
    return phase, tuple(lst)


def step(state, a):
    state = apply_p(state)
    if a:
        state = apply_t(state)
    return state


def readout(state):
    phase, bits = state
    return bits[phase // 2] if phase % 2 == 0 else 0


def guess(updated, b):
    pp = apply_p(updated)
    tpp = apply_t(pp)
    return readout(updated) ^ (b & (readout(tpp) ^ readout(pp)))


def data_parity(state):
    p = 0
    for x in state[1]:
        p ^= x
    return p


def error_parity(initial, bits):
    state = initial
    parity = 0
    for a, b in zip(bits, bits[1:]):
        state = step(state, a)
        parity ^= guess(state, b) ^ a ^ b
    return parity


def streams(n):
    """Binary inputs of length n+1 with terminal zero (n transition steps)."""
    return tuple(s for s in product(range(2), repeat=n + 1) if s[-1] == 0)


def all_states(d):
    n = 2 * d + 1
    return tuple((p, bits) for p in range(n) for bits in product(range(2), repeat=d + 1))


class OddWindow(unittest.TestCase):
    def test_input_maps_are_permutations(self):
        for d in (1, 2, 3):
            states = all_states(d)
            for a in (0, 1):
                image = {step(s, a) for s in states}
                self.assertEqual(image, set(states))

    def test_error_parity_matches_initial_data(self):
        for d in (1, 2, 3):
            n = 2 * d + 1
            for bits in streams(n):
                for initial in all_states(d):
                    self.assertEqual(
                        error_parity(initial, bits),
                        data_parity(initial),
                    )


if __name__ == "__main__":
    unittest.main()