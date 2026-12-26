from collections import Counter
from itertools import product
import unittest


def distribution(rule, width, n):
    result = Counter()
    for w in product('01', repeat=n+width-1):
        clip = ''.join(rule[''.join(w[j:j+width])] for j in range(n))
        result[clip] += 3**w.count('0')
    return result


class Alphabet(unittest.TestCase):
    def test_all_binary_pair_rules(self):
        for bits in product('01', repeat=4):
            rule = dict(zip(('00', '01', '10', '11'), bits))
            for n in range(1, 9):
                c = distribution(rule, 2, n)
                self.assertTrue(all(c[w] == c[w[::-1]] for w in c))

    def test_three_symbols(self):
        c = distribution({'00':'C', '01':'B', '10':'A', '11':'A'}, 2, 2)
        self.assertEqual((c['AC'], c['CA']), (9, 0))

    def test_one_extra_lag(self):
        rule = {f'{i:03b}': str(int(i in (0, 3))) for i in range(8)}
        for n in range(1, 4):
            c = distribution(rule, 3, n)
            self.assertTrue(all(c[w] == c[w[::-1]] for w in c))
        c = distribution(rule, 3, 4)
        self.assertEqual((c['1101'], c['1011']), (81, 0))
        self.assertEqual(sum(c.values()), 4**6)


if __name__ == '__main__':
    unittest.main()
