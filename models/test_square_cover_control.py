"""Balanced software control. The decoder sees only the measured sequence."""
from math import cos, pi, sin, sqrt
from random import Random
import unittest

from models.square_cover import record
from models.square_cover_noise import bounded_lift
from models.square_matching import dot


def reversal(frames, d, a, eps):
    """Forced choice using the fine-scale decoder even on coarse displays."""
    path = [bounded_lift(frame, d, a, eps) for frame in frames]
    sign = dot(path[0], path[-1])
    for x, y in zip(path, path[1:]):
        sign *= dot(x, y)
    return sign < 0


def trial(d, seed, a=1/20):
    rng = Random(seed)
    m = d//2
    axes = list(range(d))
    rng.shuffle(axes)
    def direction(t):
        coords = [cos(pi*t)/sqrt(m)]*m + [sin(pi*t)/sqrt(m)]*m + [0.]*(d%2)
        return tuple(coords[i] for i in axes)

    moving = [record(direction(i/8), a) for i in range(9)]
    base = moving[0]
    width = 2*a/d
    eps = a/(5000*d)
    offsets = {k:rng.uniform(-width,width) for k in base}
    jitter = [{k:rng.uniform(-eps,eps) for k in base} for _ in moving]
    def measure(frames, mode):
        for i, frame in enumerate(frames):
            if mode == 'fixed':
                yield {k:v+offsets[k] for k,v in frame.items()}
            elif mode == 'coarse':
                yield {k:base[k]+width*round((v-base[k])/width) for k,v in frame.items()}
            else:
                yield {k:v+jitter[i][k] for k,v in frame.items()}

    result = {}
    for mode in ('fixed','coarse','fine'):
        pair = [list(measure(path,mode)) for path in ([base]*9, moving)]
        if mode == 'fixed':
            # Evaluate motion only. A fixed offset cancels in time differences.
            answers = [any(frame != seq[0] for frame in seq) for seq in pair]
        else:
            answers = [reversal(seq,d,a,eps) for seq in pair]
        result[mode] = (pair[0] == pair[1], int(not answers[0])+int(answers[1]))
    return result


class PairedControl(unittest.TestCase):
    def test_balanced(self):
        for d in (8,9,16,33):
            for seed in range(4):
                with self.subTest(d=d,seed=seed):
                    self.assertEqual(trial(d,seed), {
                        'fixed': (False,2), 'coarse': (True,1), 'fine': (False,2)})
