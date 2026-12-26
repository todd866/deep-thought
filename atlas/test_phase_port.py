import math
import unittest


def pulse_word(p: int) -> bytes:
    """Length-2P binary word with 1s on positive powers of 2 (1, 2, 4, ..., P)."""
    return bytes(1 if t > 0 and (t & (t - 1)) == 0 else 0 for t in range(2 * p))


def first_lasso_repeat(word: bytes, r: int, reversible: bool = False) -> int:
    """Least j with i < j, i % r == j % r, word[j:] == word[i : i + n - j] (i = 0 only if reversible), else n."""
    n = len(word)
    mv = memoryview(word)
    for j in range(1, n):
        if reversible:
            if j % r == 0 and mv[j:] == mv[: n - j]:
                return j
        else:
            for i in range(j % r, j, r):
                if mv[j:] == mv[i : i + n - j]:
                    return j
    return n


class TestPhaseCounts(unittest.TestCase):
    def test_suffix_lower_bounds(self):
        for k in range(3, 10):
            p = 2**k
            word = pulse_word(p)
            for r in (2, 4):
                for rev in (False, True):
                    j = first_lasso_repeat(word, r, rev)
                    self.assertEqual(math.ceil(j/r), 2*p//r if rev else p//r+2)


class TestDyadicSampling(unittest.TestCase):
    def test_rescaling_and_counters(self):
        for k in range(3, 13):
            p = 2**k
            marks = {1 << j for j in range(k+1)}
            for power in range(1, k-1):
                r = 2**power
                for rev in (False, True):
                    size = 2*p//r if rev else p//r+2
                    u = h = 0
                    for t in range(2*p):
                        pulse = u*r+h in marks
                        self.assertEqual(pulse, t in marks)
                        if h == 0:
                            self.assertEqual(pulse, t//r in marks)
                        h = (h+1)%r
                        if h == 0:
                            u = (u+1)%size if rev else min(u+1, size-1)
                    self.assertEqual(u, 0 if rev else size-1)

class TestRegister(unittest.TestCase):
    def test_register_gate(self):
        for k in range(1, 8):
            p = 4**k
            x = 0
            word = []
            for t in range(2*p+1):
                word.append(x)
                x ^= int(t > 0 and t & (t-1) == 0)
            self.assertEqual(word[0], word[p])
            self.assertEqual(set(word[p+1:]), {1})
            for rev in (False, True):
                size = (4*p-1)//3 if rev else (2*p+4)//3
                length = 2*p+1 if rev else p+2
                counts = [0, 0]
                path = []
                for bit in word[:length]:
                    path.append((counts[bit], bit))
                    counts[bit] += 1
                self.assertEqual(max(counts), size)
                table = dict(zip(path, path[1:] + [path[0] if rev else path[-1]]))
                for i in range(size):
                    for bit in (0, 1):
                        table.setdefault((i, bit), (i, bit))
                if rev:
                    self.assertEqual(set(table.values()), set(table))
                state = (0, 0)
                for value in word:
                    self.assertEqual(state[1], value)
                    state = table[state]


if __name__ == "__main__":
    unittest.main()
