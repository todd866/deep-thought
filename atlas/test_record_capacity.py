"""Check the reusable binary writer, including states outside the valid horizon."""
from itertools import product
from unittest import TestCase


class RecordCapacity(TestCase):
    def test_every_state(self):
        for n in range(11):
            size = 2**(n+1)-1
            for b in range(2):
                self.assertEqual({(2*i+1+b)%size for i in range(size)},set(range(size)))
            words = {}
            for k in range(n+1):
                for word in product(range(2),repeat=k):
                    x = 0
                    for b in word:
                        x = (2*x+1+b)%size
                    self.assertNotIn(x,words)
                    self.assertEqual((x+1).bit_length()-1,k)
                    words[x] = word
            self.assertEqual(len(words),size)
            self.assertEqual((2**(n+1)-1)%size,0)  # next all-zero word collides

    def test_silence(self):
        for n in range(7):
            size = 2**(n+1)-1
            for seq in product((None,0,1),repeat=n):
                x = 0
                for b in seq:
                    if b is not None:
                        x = (2*x+1+b)%size
                self.assertEqual(bin(x+1)[3:],''.join(str(b) for b in seq if b is not None))

    def test_unprepared(self):
        for n in range(1,6):
            size = 2**(n+1)-1
            for word in product(range(2),repeat=n):
                counts = [0]*size
                for x in range(size):
                    for b in word:
                        x = (2*x+1+b)%size
                    counts[x] += 1
                self.assertEqual(counts,[1]*size)
