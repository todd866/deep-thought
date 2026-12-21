"""Independent microscopic checks of the autonomous controller port network."""
from itertools import product
import unittest

from atlas.test_auto_mirror import variants
from atlas.test_pair_program import network
from atlas.test_switch_word import compile_word


LIFETIMES = (1, 2, 4)


def phase(slot, lifetime):
    return slot if slot >= 0 else 2 * lifetime + 1 + slot


def joint_maps(b, u, windows):
    states = [(x, y) for x in b for y in windows]
    joint_b = {(x, y): (b[x], y[::-1]) for x, y in states}
    joint_u = {(x, y): (u[y[0]][x], y[0] + y[:0:-1]) for x, y in states}
    return joint_b, joint_u


def micro_network(b, u, windows, lifetime):
    joint_b, joint_u = joint_maps(b, u, windows)
    site, link, display = network(joint_b, joint_u, lifetime)
    return joint_b, joint_u, site, link, display


class MicroController(unittest.TestCase):
    def assert_micro_laws(self, joint_b, joint_u, site, link, display, lifetime):
        period = 2 * lifetime + 1
        self.assertEqual(len(site), len(joint_b) * period)
        self.assertEqual(len(link), len(site))
        for state in joint_b:
            for pairing in (joint_b, joint_u):
                self.assertIn(pairing[state], joint_b)
                self.assertNotEqual(pairing[state], state)
                self.assertEqual(pairing[pairing[state]], state)
        for port in site:
            self.assertEqual(display[site[port]], display[port])
            for pairing in (site, link):
                self.assertNotEqual(pairing[port], port)
                self.assertEqual(pairing[pairing[port]], port)
            state, slot = port
            i = phase(slot, lifetime)
            self.assertEqual(display[port], None if i == 0 else state)
            nxt_state, nxt_slot = link[site[port]]
            self.assertEqual(phase(nxt_slot, lifetime), (i + 1) % period)
            if i == lifetime:
                self.assertEqual(nxt_state, joint_u[state])
                self.assertNotEqual(nxt_state, state)
            elif i == 2 * lifetime:
                self.assertEqual(nxt_state, joint_b[state])
                self.assertNotEqual(nxt_state, state)
            else:
                self.assertEqual(nxt_state, state)

    def run_block(self, start, site, link, display, joint_b, joint_u, lifetime):
        self.assertIsNone(display[start])
        self.assertEqual(start[1], 0)
        state = start[0]
        emissions = []
        port = start
        for step_idx in range(1, 2 * lifetime + 2):
            port = link[site[port]]
            self.assertEqual(phase(port[1], lifetime), step_idx % (2 * lifetime + 1))
            if step_idx <= lifetime:
                self.assertEqual(display[port], state)
                emissions.append(display[port][1][0])
            elif step_idx <= 2 * lifetime:
                self.assertEqual(display[port], joint_u[state])
                emissions.append(display[port][1][0])
            else:
                self.assertIsNone(display[port])
                self.assertEqual(port, (joint_b[joint_u[state]], 0))
        return port, emissions

    def test_phase_gate_and_joint_site_laws(self):
        words = ("AB", "AAB", "ABC", "ABCA", "ABCABC")
        for word in words:
            b, u = compile_word(word)
            windows = variants(word)
            for lifetime in LIFETIMES:
                joint_b, joint_u, site, link, display = micro_network(
                    b, u, windows, lifetime
                )
                self.assert_micro_laws(
                    joint_b, joint_u, site, link, display, lifetime
                )

    def test_nonpalindromes_constant_emission_and_mirror_return(self):
        words = [
            "".join(letters)
            for n in range(2, 6)
            for letters in product("AB", repeat=n)
            if letters != letters[::-1]
        ]
        words.extend(
            "".join(letters)
            for n in range(2, 5)
            for letters in product("ABC", repeat=n)
            if letters != letters[::-1]
        )
        words.extend(("ABCAB", "ABCABC", "ABACAB"))
        for word in words:
            b, u = compile_word(word)
            windows = variants(word)
            for lifetime in LIFETIMES:
                joint_b, joint_u, site, link, display = micro_network(
                    b, u, windows, lifetime
                )
                self.assert_micro_laws(
                    joint_b, joint_u, site, link, display, lifetime
                )
                start = (((0, 0), word), 0)
                global_mirror = site[start]
                self.assertEqual(global_mirror, ((b[0, 0], word[::-1]), 0))
                port = start
                for lap in range(2):
                    for idx, letter in enumerate(word):
                        self.assertEqual(port[0][1], word[idx:] + word[:idx])
                        port, emissions = self.run_block(
                            port, site, link, display, joint_b, joint_u, lifetime
                        )
                        self.assertEqual(emissions, [letter] * (2 * lifetime))
                        self.assertNotEqual(port, global_mirror)
                    expected_memory = b[0, 0] if lap == 0 else (0, 0)
                    self.assertEqual(port, ((expected_memory, word), 0))
                    self.assertNotEqual(port, global_mirror)

    def test_same_network_phases_and_palindrome_start_negative_control(self):
        b, u = compile_word("AAB")
        windows = variants("AAB")
        for lifetime in LIFETIMES:
            joint_b, joint_u, site, link, display = micro_network(
                b, u, windows, lifetime
            )
            self.assert_micro_laws(joint_b, joint_u, site, link, display, lifetime)
            for initial, target_memory in (
                ("AAB", b[0, 0]),
                ("BAA", b[0, 0]),
                ("ABA", (0, 0)),
            ):
                start = (((0, 0), initial), 0)
                port = start
                for letter in initial:
                    port, emissions = self.run_block(
                        port, site, link, display, joint_b, joint_u, lifetime
                    )
                    self.assertEqual(emissions, [letter] * (2 * lifetime))
                self.assertEqual(port, ((target_memory, initial), 0))

    def test_long_cycles_require_hidden_motion(self):
        for n in range(1, 8):
            for letters in product("ABC", repeat=n):
                y = "".join(letters)
                z = y[1:] + y[:1]
                if y == y[0] + y[:0:-1] and z == z[0] + z[:0:-1]:
                    self.assertEqual(z[1:] + z[:1], y)

    def test_broken_gate_emission_negative_control(self):
        b, u = compile_word("AAB")
        windows = variants("AAB")
        states = [(x, y) for x in b for y in windows]
        # Using K_bad(y) = y[::-1] violates emit(K(y)) == emit(y), so U is not an involution.
        bad_u = {(x, y): (u[y[0]][x], y[::-1]) for x, y in states}
        self.assertNotEqual(bad_u[bad_u[(0, 0), "AAB"]], ((0, 0), "AAB"))
        # Even forcing a valid involution U_swap that mixes AAB and BAA across the gate
        # breaks constant emission across the two halves of a block.
        joint_b = {(x, y): (b[x], y[::-1]) for x, y in states}
        swap_y = {"AAB": "BAA", "BAA": "AAB", "ABA": "ABA"}
        swap_u = {(x, y): (u["A"][x], swap_y[y]) for x, y in states}
        for lifetime in LIFETIMES:
            site, link, display = network(joint_b, swap_u, lifetime)
            port = (((0, 0), "AAB"), 0)
            emissions = []
            for _ in range(2 * lifetime):
                port = link[site[port]]
                emissions.append(display[port][1][0])
            self.assertEqual(emissions, ["A"] * lifetime + ["B"] * lifetime)
            self.assertNotEqual(len(set(emissions)), 1)


if __name__ == "__main__":
    unittest.main()
