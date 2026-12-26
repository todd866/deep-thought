import unittest


def is_pulse(t: int) -> bool:
    return t > 0 and (t & (t - 1)) == 0


def generate(n: int):
    x = y = 0
    xs, triples = [], []
    for t in range(n):
        xs.append(x)
        triples.append((x, x ^ y, y ^ (t & 1)))
        if is_pulse(t):
            x ^= 1
        if t & 1:
            y ^= 1
    return xs, triples


def predict_next_triple(triple: tuple[int, int, int]) -> tuple[int, int, int]:
    x, xy, yp = triple
    y = x ^ xy
    p = y ^ yp
    y_next = y ^ p
    p_next = p ^ 1
    return (x, x ^ y_next, y_next ^ p_next)


def triple_index(triple: tuple[int, int, int]) -> int:
    a, b, c = triple
    return (a << 2) | (b << 1) | c


class OnlineTriplePredictionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.xs, cls.triples = generate(130)

    def test_one_step_predictor_errs_exactly_at_pulses(self):
        errs = [
            t
            for t in range(129)
            if predict_next_triple(self.triples[t]) != self.triples[t + 1]
        ]
        expected = [t for t in range(129) if is_pulse(t)]
        self.assertEqual(errs, expected)

    def test_all_memoryless_x_predictors_err_for_dyadic_gt_4(self):
        for a in (8, 16, 32, 64):
            interval = range(a + 1, 2 * a + 1)
            for mask in range(1 << 8):
                errs = sum(
                    ((mask >> triple_index(self.triples[t])) & 1) != self.xs[t + 1]
                    for t in interval
                )
                self.assertGreaterEqual(errs, 1, f"a={a}, mask={mask}")

    def test_threshold_tight_for_a_eq_4(self):
        def perfect_on_4_to_8(triple: tuple[int, int, int]) -> int:
            x, xy, yp = triple
            y = x ^ xy
            p = y ^ yp
            return x ^ int(y == 0 and p == 0)

        for t in range(5, 9):
            self.assertEqual(perfect_on_4_to_8(self.triples[t]), self.xs[t + 1])


    def test_phase_counter_reaches_bound_on_one_interval(self):
        for k in range(2, 15):
            a = 2**k
            size = a // 4
            xs, triples = generate(2*a + 2)
            counter = 0
            for t in range(2*a + 1):
                x, xy, yp = triples[t]
                y = x ^ xy
                phase = 2*y + (y ^ yp)
                guess = x ^ int(counter == 0 and phase == 0)
                if t > a:
                    self.assertEqual(guess, xs[t+1])
                if phase == 3:
                    counter = (counter + 1) % size


if __name__ == "__main__":
    unittest.main()
