import unittest


def step(state: tuple[int, ...]) -> tuple[int, ...]:
    nxt = [(state[0] + 1) % 3]
    for left, x in zip(state, state[1:]):
        nxt.append((x + 1) % 3 if left == 2 else 2 - x)
    return tuple(nxt)


def extend_w(w: str) -> str:
    x = 1
    out = []
    for _ in range(3):
        for ch in w:
            x = (x + 1) % 3 if ch == "2" else 2 - x
            out.append(str(x))
    return "".join(out)


class TritChainTest(unittest.TestCase):
    def test_chain_through_k9(self) -> None:
        w = "201"
        for k in range(1, 10):
            if k > 1:
                w = extend_w(w)

            n = 3**k
            start = (0,) * k
            all_ones = (1,) * k
            state = start
            seen = set()
            ones_at = []
            last_site = []

            for t in range(n):
                seen.add(state)
                if state == all_ones:
                    ones_at.append(t)
                last_site.append(str(state[-1]))
                state = step(state)

            last = "".join(last_site)
            with self.subTest(k=k):
                self.assertEqual(len(seen), n)
                self.assertEqual(state, start)
                self.assertEqual(ones_at, [(n - 1) // 2])
                self.assertEqual(len(last), len(w))
                self.assertIn(last, w + w)
                origin = (n // 2 + k) % n
                self.assertEqual(last[origin:] + last[:origin], w)
                self.assertEqual(w[-1], "1")
                self.assertEqual(w.count("2") % 2, 1)
                self.assertTrue(all(w[i:i+2] in ("11", "20") for i in range(0, n-1, 2)))


if __name__ == "__main__":
    unittest.main()
