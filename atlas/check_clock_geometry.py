"""Compare actual half-step answers on all minimal layouts for q=4,6."""
from itertools import product


def has_half(word):
    n = len(word)
    return any(all(word[(i + 2*m) % n] == word[(i + 1) % n]
                   for i in range(n)) for m in range(n))


def small(q):
    p = q - 1
    d = q // (q & -q)
    rejected = {w for w in product((0, 1), repeat=q) if not has_half(w)}
    accepted = [w for w in product((0, 1), repeat=p) if has_half(w)]
    count = 0
    best = p*q
    for offsets in product(range(p), repeat=q):
        sites = [r + q*j for r, j in enumerate(offsets)]
        works = all(tuple(w[i % p] for i in sites) not in rejected for w in accepted)
        rule = all(sites[i] % p == sites[i % d] % p for i in range(q))
        assert works == rule
        if works:
            count += 1
            best = min(best, max(sites)-min(sites)+1)
    assert count == p**d and best == (q-d)*p+d
    print(q, count, 'valid layouts modulo pq out of', p**q, 'minimum width', best)


if __name__ == '__main__':
    for q in (4, 6):
        small(q)
    for q in range(2, 514, 2):
        p = q-1
        d = q // (q & -q)
        sites = [r % d + (-(r // d) % (q // d))*p*d for r in range(q)]
        assert all(i % q == r for r, i in enumerate(sites))
        assert max(sites)+1 == (q-d)*p+d
        if q in (14, 16, 18, 20):
            print(q, max(sites)+1, sorted(sites))
