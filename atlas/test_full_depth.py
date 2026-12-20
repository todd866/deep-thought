"""Exact checks that compare adaptive policies with repeated deep readings."""
from unittest import TestCase

from atlas.test_joint_cost import F, joint_min_error, one_final_error


class FullDepth(TestCase):
    def test_deepest_reads_optimal(self):
        priors = (F(1, 2), F(1, 3), F(4, 5), F(1, 100))
        for D in range(1, 5):
            for t in range(1, 6):
                budget = D - 1 + t
                for prior in priors:
                    with self.subTest(D=D, t=t, budget=budget, prior=prior):
                        want = one_final_error(D, D, prior, reads=t)
                        got = joint_min_error(D, budget, prior)
                        self.assertEqual(got, want)

    def test_equal_prior_depth_ten_read_pattern(self):
        D = 10
        prior = F(1, 2)
        for t in range(1, 8):
            e = one_final_error(D, D, prior, reads=t)
            if t % 2 == 0:
                self.assertEqual(e, one_final_error(D, D, prior, reads=t - 1))
            elif t >= 3:
                self.assertLess(e, one_final_error(D, D, prior, reads=t - 2))
