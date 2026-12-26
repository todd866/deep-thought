import itertools
import unittest

from test_relay_stream import step


def recode(site: int, x: int) -> int:
    if x == 2 * (site % 2):
        return 0
    if x == 1:
        return 2
    return 1


def diagonal_sum_mod(init: tuple[int, ...]) -> int:
    k = len(init)
    mod = 2 * k + 1
    state = init
    total = 0
    for i in range(k):
        total = (total + recode(i, state[i])) % mod
        if i + 1 < k:
            state = step(state)
    return total


class TestRelayModularSum(unittest.TestCase):
    def test_unmatched_delay_can_destroy_recovery(self):
        # Three cells, three ticks per half-turn. In units of pi/3.
        delay, spacing = 2, 13
        # 13 + 2 = 15. Comparing that arrival with launch loses the sine term.
        self.assertEqual((spacing + delay) % 3, 0)
        self.assertEqual(((spacing + delay) - delay) % 3, 1)

    def test_dial_reversal(self):
        for k in range(1, 9):
            modulus = 2*k+1
            for i in range(k):
                self.assertEqual({recode(i, x) for x in range(3)}, {0, 1, 2})
                for digit in range(3):
                    self.assertEqual({(v+digit) % modulus for v in range(modulus)},
                                     set(range(modulus)))

    def test_exhaustive_recognition(self) -> None:
        for k in range(1, 9):
            with self.subTest(k=k):
                zero_states = []
                one_states = []
                for init in itertools.product((0, 1, 2), repeat=k):
                    s = diagonal_sum_mod(init)
                    if s == 0:
                        zero_states.append(init)
                    elif s == 2 * k:
                        one_states.append(init)
                self.assertEqual(zero_states, [(0,) * k])
                self.assertEqual(one_states, [(1,) * k])

    def test_travelling_modular_sum_messages(self) -> None:
        for k in range(1, 9):
            with self.subTest(k=k):
                mod = 2 * k + 1
                period = 3**k
                half = period // 2
                state = (0,) * k
                incoming: list[int | None] = [None] * k
                zero_hits = []
                one_hits = []

                for t in range(2 * period + k - 1):
                    incoming[0] = 0
                    outgoing = [
                        None if msg is None else (msg + recode(i, state[i])) % mod
                        for i, msg in enumerate(incoming)
                    ]
                    out = outgoing[-1]
                    if out == 0:
                        zero_hits.append(t)
                    elif out == 2 * k:
                        one_hits.append(t)
                    incoming = [None] + outgoing[:-1]
                    state = step(state)

                self.assertEqual(zero_hits, [k - 1, period + k - 1])
                self.assertEqual(one_hits, [k - 1 + half, period + k - 1 + half])


if __name__ == "__main__":
    unittest.main()
