"""Check finite examples with exact dyadic updates in full turns."""
from itertools import product


def horizon(k):
    n = 0
    while k * 3**n >= 4**n:
        n += 1
    return 3*n


def compatible(nums, den, radius_den):
    # The common record may split the discrepancy between two predictions.
    return all(min(z % den, -z % den)*radius_den <= 2*den for z in nums)


def check(profile, den, k, radius_den):
    assert max(profile)-min(profile) <= 2*k*den
    current = profile
    for _ in range(horizon(k)+1):
        if not compatible(current, den, radius_den):
            return False
        current = tuple(x+y for x,y in zip(current, current[1:]+current[:1]))
        den *= 2
    # At cutoff the rounded differences must be one common integer.
    assert len({(2*z+den)//(2*den) for z in current}) == 1
    for _ in range(8):
        assert compatible(current, den, radius_den)
        current = tuple(x+y for x,y in zip(current, current[1:]+current[:1]))
        den *= 2
    return True


if __name__ == "__main__":
    total = survivors = 0
    # 1/16 turn error radius, ordinary pairwise tolerance 1/8.
    for m in range(1, 6):
        for nums in product((-8, -7, -1, 0, 1, 7, 8), repeat=m):
            exact = tuple(round(z/8) for z in nums)
            expected = exact == exact[2:]+exact[:2] and (exact[0]+exact[-1]) % 2 == 0
            ok = check(nums, 8, 1, 16)
            assert ok == expected
            survivors += ok
            total += 1
    # A one-site perturbation on three sites remains invisible through n.
    for n in range(21):
        v = (2**n, 0, 0)
        for t in range(n+2):
            assert compatible(v, 2**t, 16) == (t <= n)
            v = tuple(x+y for x,y in zip(v, v[1:]+v[:1]))
    print(total, "profiles,", survivors, "compatible,", 21, "delayed splits")
    for k in (1, 2, 3, 9, 100, 1000, 10**6):
        print(k, horizon(k))
