"""Exact half-turn numerators. Denominator doubles at every synchronous step."""
a = [1, 1] + [0] * 26
b = a.copy()
b[2] += 4
den = 2
first = None
for t in range(601):
    assert sum(a) == den and sum(b) == 3 * den
    if t == 0:
        assert all((x-y) % (2*den) == 0 for x, y in zip(a, b))
    if t == 1:
        assert any((x-y) % (2*den) != 0 for x, y in zip(a, b))
    assert max(b)*180 >= 7*den
    if max(a)*180 < 7*den and first is None:
        first = t
    if first is not None:
        assert max(a)*180 < 7*den
    if t in (491, 492):
        print(t, max(a)*180/den)
    a, b = ([x+y for x, y in zip(s, s[1:]+s[:1])] for s in (a, b))
    den *= 2
assert first == 492
