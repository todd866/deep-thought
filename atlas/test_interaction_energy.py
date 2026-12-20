from fractions import Fraction as Q
from unittest import TestCase


def wave(s, w):
    return (-1)**((s & w).bit_count())


class OrderEnergy(TestCase):
    def test_spectrum(self):
        for n in range(1, 7):
            words = range(2**n)
            a = [((s*7+2) % 11)-5 for s in words]
            f = [sum(a[s]*wave(s, w) for s in words) for w in words]
            self.assertEqual(sum(x*x for x in f), len(words)*sum(c*c for c in a))
            edges = sum((f[w]-f[w ^ (1 << i)])**2 for w in words for i in range(n))
            self.assertEqual(Q(edges, 4*len(words)), sum(s.bit_count()*a[s]**2 for s in words))

    def test_pair_floor(self):
        for n in range(1, 8):
            axes = [0] + [1 << i for i in range(n)]
            masks = [i ^ j for i in axes for j in axes if i != j]
            energy = len(masks)
            self.assertEqual(energy, n*(n+1))
            # Distances depend only on the xor of the two words.
            margins = []
            for w in range(1, 2**n):
                q = sum((wave(s, w)-wave(s, 0))**2 for s in masks)//4
                h = w.bit_count()
                self.assertEqual(q, 2*h*(n+1-h))
                margins.append(Q(q, energy))
            self.assertEqual(min(margins), Q(2, n+1))

    def test_parity_collision(self):
        for n in range(2, 7):
            mask = 2**n-1
            for w in range(2**n):
                for i in range(n):
                    self.assertEqual(wave(mask, w), -wave(mask, w ^ (1 << i)))
                self.assertEqual(wave(mask, w), wave(mask, w ^ 3))
