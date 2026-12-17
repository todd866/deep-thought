from collections import Counter
from math import comb
import unittest
from models.square_packing import certificate,excess,generator,word


class Packing(unittest.TestCase):
    def test_every_difference(self):
        rows = generator()
        hist = certificate(rows,1024)
        self.assertEqual(hist,{0:1023,32:16368,-32:15376})
        direct = Counter(1024-2*word(rows,i).bit_count() for i in range(1,32768))
        self.assertEqual(hist,direct)
        self.assertEqual(sum(hist.values())*16384,comb(32768,2))

    def test_mask_all_changes(self):
        hist = certificate(generator(),1024)
        for rho in (1/8,1/1000,1e-12):
            vals = [excess(q/1024,rho) for q in hist]
            self.assertLessEqual(max(vals)-min(vals),rho/256)
            self.assertGreater(min(vals),rho/16)
            self.assertEqual(excess(1,rho),0.)

    def test_duplicate_detected(self):
        rows = generator()
        rows[-1] = rows[0]
        self.assertIn(1024,certificate(rows,1024))
