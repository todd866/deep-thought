from collections import defaultdict, deque
import math, unittest

def write_stack(s, b):
    r = (s[-1],) + s[:-1]
    return (r[0] ^ b,) + r[1:]

def undo_stack(s, tag):
    x = (s[0] ^ tag,) + s[1:]
    return x[1:] + (x[0],)

class TestShadowDeletionQueue(unittest.TestCase):
    def test_numerical_bounds(self):
        for d, j, target in ((12, 4, 31), (60, 20, 3997654444)):
            inputs = math.comb(d, j)
            transcripts = 1 << j
            self.assertLess((target-1)*transcripts, inputs)
            self.assertLessEqual(inputs, target*transcripts)

    def test_register_permutations(self):
        from itertools import product
        for d in range(1, 9):
            for s in product((0, 1), repeat=d):
                for a in (0, 1):
                    self.assertEqual(undo_stack(write_stack(s, a), a), s)
                    self.assertEqual(write_stack(undo_stack(s, a), a), s)

    def test_shadow_deletion_queue(self):
        for d in range(1, 6):
            start = ((), (0,) * d)
            seen, dq, tags = {start}, deque([start]), defaultdict(set)
            while dq:
                q, s = dq.popleft()
                self.assertLessEqual(len(q), d)
                self.assertEqual(len(s), d)
                self.assertEqual(s[len(q):], (0,) * (d - len(q)))
                if len(q) < d:
                    for b in (0, 1):
                        s2 = write_stack(s, b)
                        self.assertEqual(s2, (b,) + s[:-1])
                        self.assertEqual(undo_stack(s2, b), s)
                        nxt = (q + (b,), s2)
                        if nxt not in seen:
                            seen.add(nxt)
                            dq.append(nxt)
                for i in range(len(q)):
                    tag = s[0]
                    tags[(q, i)].add(tag)
                    s2 = undo_stack(s, tag)
                    self.assertEqual(s2, s[1:] + (0,))
                    self.assertEqual(write_stack(s2, tag), s)
                    nxt = (q[:i] + q[i + 1:], s2)
                    if nxt not in seen:
                        seen.add(nxt)
                        dq.append(nxt)
            queues = {q for q, _ in seen}
            self.assertEqual(len(queues), (1 << (d + 1)) - 1)
            self.assertEqual(max(len(q) for q in queues), d)
            self.assertTrue(all((q, q[::-1] + (0,) * (d - len(q))) in seen for q in queues))
            self.assertEqual(len(tags), sum(k * (1 << k) for k in range(1, d + 1)))
            self.assertEqual(any(s[:len(q)] != q and s[:len(q)] != q[::-1] for q, s in seen), d >= 2)
            self.assertEqual(any(len(t) > 1 for t in tags.values()), d >= 2)
            for j in range(d + 1):
                ctrl = {s for q, s in seen if q == (0,) * (d - j)}
                self.assertGreaterEqual(len(ctrl), math.ceil(math.comb(d, j) / (1 << j)))

if __name__ == "__main__":
    unittest.main()
