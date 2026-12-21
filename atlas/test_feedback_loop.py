"""Compare direct register assignments with the minimal observation refinement."""
from itertools import product
from unittest import TestCase, main


def partitions(n):
    if n == 1:
        yield (0,)
        return
    for prefix in partitions(n-1):
        for i in range(max(prefix)+2):
            yield prefix + (i,)


def tracks(view, errors):
    for r in product(range(2), repeat=max(view)+1):
        if all(r[view[i-1]] ^ r[view[i]] == errors[i-1] for i in range(len(view))):
            return True
    return False


def separates(fine, coarse):
    return len(set(zip(fine, coarse))) == len(set(fine))


class FeedbackLoop(TestCase):
    def test_minimal_view(self):
        for n in range(1, 6):
            views = list(partitions(n))
            for errors in product(range(2), repeat=n):
                valid = [v for v in views if tracks(v, errors)]
                if sum(errors) % 2:
                    self.assertFalse(valid)
                    continue
                memory = [0]
                for bit in errors[:-1]:
                    memory.append(memory[-1] ^ bit)
                for view in views:
                    best = min(len(set(v)) for v in valid if separates(v, view))
                    self.assertEqual(best, len(set(zip(view, memory))))

    def test_four_cycle(self):
        self.assertFalse(tracks((0,1,0,1), (0,1,0,1)))
        self.assertTrue(tracks((0,1,2,3), (0,1,0,1)))


if __name__ == '__main__':
    main()
