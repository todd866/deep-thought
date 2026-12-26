import itertools, math, unittest

def mult_order(r, n):
    k, cur = 1, r % n
    while cur != 1:
        k, cur = k + 1, (cur * r) % n
    return k

def apply_word(word, x, n, r):
    for ch in reversed(word):
        x = (x + 1) % n if ch == "A" else (r * x) % n
    return x

def build_words(n, r, d):
    t = "B" * (mult_order(r, n) - 1)
    u, v = "A", ""
    for _ in range(d):
        u, v = f"{v}B{u}{t}", f"{u}B{v}{t}"
    pad = "A" * ((-apply_word(v, 0, n, r)) % n)
    return u + pad, v + pad

def subseq_dp(word, d, dp=None):
    cur = [{"": 1}] + [{} for _ in range(d)] if dp is None else [dict(m) for m in dp]
    for ch in word:
        for k in range(d - 1, -1, -1):
            nxt = cur[k + 1]
            for s, c in cur[k].items():
                nxt[s + ch] = nxt.get(s + ch, 0) + c
    return cur

def cycle_len(word, x, n, r):
    y, k = apply_word(word, x, n, r), 1
    while y != x:
        y, k = apply_word(word, y, n, r), k + 1
    return k

class HiddenTickTest(unittest.TestCase):
    def test_hidden_tick_and_pause(self):
        for n, r in ((15, 4), (15, 11), (9, 4), (8, 3), (7, 2)):
            self.assertEqual(math.gcd(n, r), 1)
            for d in range(1, 4):
                with self.subTest(n=n, r=r, d=d):
                    u, v = build_words(n, r, d)
                    self.assertEqual(subseq_dp(u, d), subseq_dp(v, d))
                    delta, period = (r - 1) ** d, n // math.gcd(n, (r - 1) ** d)
                    for x in range(n):
                        self.assertEqual(apply_word(u, x, n, r), (x + delta) % n)
                        self.assertEqual(apply_word(v, x, n, r), x)
                        self.assertEqual(cycle_len(u, x, n, r), period)
                    init = [{"": 1}] + [{} for _ in range(d)]
                    bounds = lambda s: list(itertools.accumulate(s, lambda p, w: subseq_dp(w, d, p), initial=init))[1:]
                    ref = bounds((v,) * 4)
                    for sched in itertools.product((u, v), repeat=4):
                        self.assertEqual(bounds(sched), ref)

    def test_exact_state_count_and_finer_sampling(self):
        for n, r in ((15, 4), (15, 11), (9, 4), (8, 3), (7, 2)):
            for d in range(1, 4):
                tick, pause = build_words(n, r, d)
                self.assertEqual(len(tick), len(pause))
                period = cycle_len(tick, 0, n, r)
                if period > 1:
                    # Cumulative A counts after each elementary operation
                    # detect the first letter where the words differ.
                    self.assertNotEqual(list(itertools.accumulate(c == "A" for c in tick)),
                                        list(itertools.accumulate(c == "A" for c in pause)))
                for m in range(9):
                    phases = {apply_word("".join(w), 0, n, r)
                              for w in itertools.product((pause, tick), repeat=m)}
                    self.assertEqual(len(phases), min(m+1, period))


if __name__ == "__main__":
    unittest.main()
