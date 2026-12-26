import unittest
from itertools import chain, islice
from atlas.fault_clock import stage, STAGE, MORE
from atlas.fault_return import decode


class Return(unittest.TestCase):
    def test_all_early_starts(self):
        stream = list(chain(stage(1), stage(2), stage(3), [STAGE]))
        starts = [i for i, c in enumerate(stream) if c == STAGE]
        for i in range(starts[1]+1):
            t, used = decode(islice(stream, i, None))
            self.assertEqual(t, i)
            self.assertEqual(used, [x for x in starts if x >= i][1]-i+1)
        for i in (starts[1]+1, starts[2]-1, starts[2]):
            self.assertEqual(decode(islice(stream, i, None))[0], i)

    def test_bad_boundaries(self):
        for word in ([MORE], [STAGE]*2, [MORE, STAGE, MORE, MORE, STAGE]):
            with self.assertRaises(ValueError):
                decode(word)
