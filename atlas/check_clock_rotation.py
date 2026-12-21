"""Execute the rotating-window strategy independently of Lean's existence proof."""
from itertools import product
from check_clock_feedback import has_half


def observe(p, read):
    q = p + 1
    d = q // (q & -q)
    data = {i: read(i) for i in range(d-1, 2*d-1)}
    phase = {i % d: value for i, value in data.items()}
    # First equal seam. The constant pilot therefore gives s=0.
    s = next(j for j in range(d) if phase[j] == phase[(j-1) % d])
    for i in range(s, s+p):
        if i not in data:
            data[i] = read(i)
    if all(data[i] == phase[i % d] for i in data):
        return read(s+p) == data[s]
    j = next(j for j in range(s+1, p) if data[j-1] != data[j])
    return read(j+p) == data[j]


def verify(p, word):
    visited = set()

    def read(i):
        assert 0 <= i < 2*p and i not in visited
        visited.add(i)
        return word[i % len(word)]

    result = observe(p, read)
    assert len(visited) == p+1
    assert result == has_half(word), (p, word, visited)
    return result


if __name__ == '__main__':
    assert verify(5, (0, 0, 1)*2)
    total = 0
    for p in range(3, 16, 2):
        for n in (p, p+1):
            for word in product((0, 1), repeat=n):
                verify(p, word)
                total += 1
    print(total, 'words checked')
