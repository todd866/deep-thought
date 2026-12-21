"""Enumerate from the drag constraint, without assuming a binary alphabet."""
import unittest


def records(n):
    # t = 3 * signed turns. 3*t^2 <= 12 forces |t| <= 2.
    states = {(t, ()) for t in range(-2, 3) if (t-1) % 3 == 0}
    for i in range(n):
        states = {(v, word + (int((t-2*v) % 6 == 0),))
                  for t, word in states for v in range(-2, 3)
                  if (v-(-1)**(i+1)) % 3 == 0 and 3*t*t+(t-2*v)**2 == 12}
    return {word for _, word in states}


class SlipCode(unittest.TestCase):
    def test_counts(self):
        a, b = 1, 2
        for n in range(19):
            words = records(n)
            self.assertEqual(len(words), a)
            self.assertTrue(all(not any(x and y for x, y in zip(w, w[1:])) for w in words))
            a, b = b, a+b

    def test_old_code(self):
        words = records(10)
        self.assertEqual(len(words), 144)
        self.assertEqual(sum(not any(w[1::2]) for w in words), 32)
