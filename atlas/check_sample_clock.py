"""Exhaust the anonymous two-snapshot problem on a 4n-tick circle."""
from itertools import combinations_with_replacement, product


def check(n):
    period = 4 * n
    count = 0
    for x in combinations_with_replacement(range(period), n):
        answers = {}
        for delta in product((-1, 0, 1), repeat=n):
            y = tuple(a + d for a, d in zip(x, delta))
            picture = tuple(sorted(v % period for v in y))
            target = sum(y) % (period * n)
            assert answers.setdefault(picture, target) == target
            # Independently reconstruct using only the two modular sums
            # and the initial sheet, allowing negative positions.
            a = sum(x) % period
            b = sum(picture) % period
            lift = (b - a + period // 2) % period - period // 2
            sheet = ((sum(x) // period) + (a + lift) // period) % n
            assert b + sheet * period == target
            count += 1
    plus = tuple(range(2, period, 4))
    minus = tuple(range(-2, period - 2, 4))
    assert sorted(i % period for i in minus) == list(plus)
    assert (sum(plus) - sum(minus)) % (period * n) == period
    print(n, count, "safe transitions and one boundary collision")


if __name__ == "__main__":
    for size in range(2, 5):
        check(size)
