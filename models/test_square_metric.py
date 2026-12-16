from fractions import Fraction as F
import unittest

if __package__:
    from . import square_sweep as sweep, square_metric as metric
else:
    import square_sweep as sweep, square_metric as metric


class MetricTests(unittest.TestCase):
    def test_one_distance(self):
        for j in range(-1, 16):
            s = F(j, 24)
            self.assertEqual(metric.mean_loss(48, 1, s), sweep.mean_loss(48, s))

    def test_triangle(self):
        # Two distances give a triangular density. Integrate a cubic on each half.
        for L in (24, 48, 80):
            a = sweep.rate(L)
            def value(q):
                return sweep.slice_loss(L, q)*(2-4*(F(1, 2)-q)/a)/a
            expected = sum(w*value(F(i, 6)) for i, w in enumerate((1, 3, 3, 1)))/8
            self.assertEqual(metric.peak(L, 2), expected)

    def test_symmetry_and_peak(self):
        for m in (1, 2, 4, 8, 16, 64):
            p = metric.peak(48, m)
            self.assertGreater(p, 0)
            self.assertLessEqual(p*p*m, (F(64, 27)/48**2)**2)
            end = F(m, 2)+F(1, 24)
            self.assertEqual(metric.mean_loss(48, m, end), 0)
            s = end/2-F(1, 9)
            self.assertEqual(metric.mean_loss(48, m, s), metric.mean_loss(48, m, end-s))
            self.assertLessEqual(metric.mean_loss(48, m, s), p)
