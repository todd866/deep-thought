"""Finite check of phased gates, comparison offsets and counting bounds."""
import unittest


def gate(m, k):
    b = m*k
    q = m*b
    return [t < b+k-1 or t % b < k for t in range(q)]


class Timer(unittest.TestCase):
    def test_rotations(self):
        for m in range(1, 6):
            for k in range(1, 6):
                b = m*k
                mask = gate(m, k)
                q = len(mask)
                self.assertEqual(sum(mask), (2*m-1)*k)
                for lag in range(q):
                    x = (-lag) % b
                    for phase in range(q):
                        start = (x-phase) % q
                        for i in range(k):
                            self.assertTrue(mask[(phase+start+i) % q])
                            self.assertTrue(mask[(phase+start+lag+i) % q])

    def test_all_small_masks(self):
        for q in range(1, 13):
            for bits in range(1 << q):
                s = [i for i in range(q) if bits >> i & 1]
                counts = [0]*q
                for a in s:
                    for b in s:
                        counts[(b-a) % q] += 1
                self.assertEqual(sum(counts), len(s)**2)
                self.assertLessEqual(q*min(counts), len(s)**2)
                if q > 1:
                    self.assertLessEqual((q-1)*min(counts[1:]), len(s)*(len(s)-1))

    def test_missing_residue(self):
        for q in range(2, 9):
            p, k = 4*q, q
            for bits in range(1 << q):
                s = {i for i in range(q) if bits >> i & 1}
                diff = {(i-j) % q for i in s for j in s}
                for residue in set(range(q))-diff:
                    d = p-((p-residue) % q)
                    samples = [i for i in range(p+q+k) if i % q in s]
                    self.assertEqual(len(samples), len({i % d for i in samples}))

    def test_example(self):
        k, m = 1332, 200
        self.assertEqual(m*m*k, 53280000)
        self.assertEqual((2*m-1)*k, 531468)
        self.assertEqual((10000*k-1).bit_length(), 24)
        self.assertEqual((m*m*k-1).bit_length(), 26)


if __name__ == '__main__':
    unittest.main()
