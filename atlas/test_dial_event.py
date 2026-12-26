"""Trace actual sensors with both signs and no externally marked events."""
import unittest


class Event(unittest.TestCase):
    def test_complete_records(self):
        for n in range(3, 26):
            for m in range(1, n//2+1):
                dial = [(x < n, (x-m) % (2*n) < n) for x in range(2*n)]
                for d in range(m+1, n):
                    def trace(x, sign):
                        return tuple(dial[(x+sign*t*d) % (2*n)] for t in range(2*n))
                    traces = {s: {trace(x, s) for x in range(2*n)} for s in (-1, 1)}
                    common = traces[1] & traces[-1]
                    answers = set()
                    for sign, words in traces.items():
                        for word in words:
                            old = None
                            events = []
                            for t, (a, b) in enumerate(word[:n+1]):
                                answer = 0
                                if a == b and old is not None:
                                    answer = 1 if old == a else -1
                                    self.assertEqual(answer, sign)
                                    events.append(t)
                                if t and a and b:
                                    answers.add(answer)
                                old = None if a == b else a
                            self.assertEqual(not events, word in common)
                    self.assertEqual(answers, {-1, 0, 1})


if __name__ == '__main__':
    unittest.main()
