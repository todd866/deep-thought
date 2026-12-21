"""Paired-clock window symmetry: interior fixed and endpoint parity flipped under T."""
import unittest
from itertools import product


def lowbit(d: int) -> int:
    return d & -d


def period(d: int) -> int:
    return 2 * lowbit(d)


def active(e: int, j: int, p: int) -> bool:
    return e == int(j >= p // 2)


def rotate_left(word: tuple[int, ...]) -> tuple[int, ...]:
    return word[1:] + word[:1]


def apply_p(state: tuple[int, int, tuple[int, ...]], p: int) -> tuple[int, int, tuple[int, ...]]:
    e, j, word = state
    if e:
        j = (j + 1) % p
        word = rotate_left(word)
    return 1 - e, j, word


def read_f(state: tuple[int, int, tuple[int, ...]], d: int, p: int) -> int:
    e, j, word = state
    return word[0] if active(e, j, p) else 0


def apply_t(state: tuple[int, int, tuple[int, ...]], d: int, p: int) -> tuple[int, int, tuple[int, ...]]:
    e, j, word = state
    bits = list(word)
    if active(e, j, p):
        bits[0] ^= 1
    else:
        bits[d] ^= 1
    return e, j, tuple(bits)


def f_window(
    state: tuple[int, int, tuple[int, ...]], d: int, p: int
) -> tuple[int, ...]:
    n = 2 * d + 1
    row = []
    s = state
    for _ in range(n):
        row.append(read_f(s, d, p))
        s = apply_p(s, p)
    return tuple(row)


def assert_window_symmetry(
    test: unittest.TestCase,
    state: tuple[int, int, tuple[int, ...]],
    d: int,
    p: int,
) -> None:
    base = f_window(state, d, p)
    twin = f_window(apply_t(state, d, p), d, p)
    test.assertEqual(base[1:-1], twin[1:-1])
    test.assertNotEqual(base[0] ^ base[-1], twin[0] ^ twin[-1])


def all_states(d: int, p: int) -> tuple[tuple[int, int, tuple[int, ...]], ...]:
    words = tuple(product(range(2), repeat=d + 1))
    return tuple((e, j, w) for e in (0, 1) for j in range(p) for w in words)


class PairWindow(unittest.TestCase):
    def test_small_d_exhaustive(self):
        for d in range(1, 6):
            for state in all_states(d, period(d)):
                assert_window_symmetry(self, state, d, period(d))

    def test_d50_sample(self):
        from random import Random
        rng = Random(101)
        for _ in range(32):
            word = tuple(rng.randrange(2) for _ in range(51))
            for e, j in product(range(2), range(4)):
                assert_window_symmetry(self, (e, j, word), 50, 4)

    def test_shorter_gate_fails(self):
        for d in range(1, 13):
            p = period(d) // 2
            s = (int(not active(1, 0, p)), 0, (0,) * (d + 1))
            self.assertFalse(active(s[0], 0, p))
            self.assertEqual(f_window(s, d, p)[::2*d],
                             f_window(apply_t(s, d, p), d, p)[::2*d])

    def test_gate_existence(self):
        for d, p in product(range(1, 13), range(1, 9)):
            possible = any(all(g[(j+d) % p] != g[j] for j in range(p))
                           for g in product(range(2), repeat=p))
            self.assertEqual(possible, p % period(d) == 0)


if __name__ == "__main__":
    unittest.main()
