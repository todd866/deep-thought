"""Exhaustive bit-flip checks for the adjustable coincidence detector."""
from itertools import combinations


def words(r, length):
    return [sum(1 << t for t in range(slot, length, r)) for slot in range(r)]


def check(r, errors):
    length = (errors+1)*r-1
    ideal = words(r, length)
    assert min((x ^ y).bit_count() for x,y in combinations(ideal, 2)) == 2*errors+1
    shorter = words(r, length-1)
    assert shorter[-1].bit_count() == shorter[-2].bit_count() == errors
    cases = 0
    for slot, word in enumerate(ideal):
        for count in range(errors+1):
            for bad in combinations(range(length), count):
                read = word ^ sum(1 << n for n in bad)
                matches = [i for i,w in enumerate(ideal) if (read ^ w).bit_count() <= errors]
                assert matches == [slot]
                cases += 1
    print(r, "residues,", errors, "errors,", length, "crossings,", cases, "cases")
    return cases


if __name__ == "__main__":
    print("total", sum(check(*args) for args in [(2, 3), (5, 2), (17, 2), (47, 1)]))
