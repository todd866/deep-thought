"""Executable forward schedule with one whole symbol per probe."""
from itertools import product
from check_clock_feedback import has_half


def observe(p, read):
    q = p + 1
    d = q // (q & -q)
    data = [read(i) for i in range(p-2)]
    if data[d-1] == data[0]:
        data.extend((read(p-2), read(p-1)))
        if all(x == data[i % d] for i, x in enumerate(data)):
            return read(p) == data[0]
    else:
        b, c = read(p-1), read(p)
        if c != data[0]:
            data.extend((read(2*p-1), b, c))
            return all(x == data[i % d] for i, x in enumerate(data))
    j = next(i for i in range(1, len(data)) if data[i-1] != data[i])
    return read(p+j) == data[j]


def verify(p, word):
    sites = []

    def read(i):
        assert 0 <= i < 2*p and (not sites or sites[-1] < i)
        sites.append(i)
        return word[i % len(word)]

    decision = observe(p, read)
    assert len(sites) == p+1
    assert decision == has_half(word), (p, word, sites)


if __name__ == '__main__':
    for alphabet, limit in ((range(2), 16), (range(3), 10),
                            (list(product(range(2), repeat=2)), 8)):
        count = 0
        for p in range(3, limit, 2):
            for n in (p, p+1):
                for word in product(alphabet, repeat=n):
                    verify(p, word)
                    count += 1
        print(len(alphabet), 'symbols:', count, 'cases passed')
