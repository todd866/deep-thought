"""Enumerate all parity readouts on finite periodic rows, independently of Mask."""
checked = 0
for p in (1, 2, 4, 8, 16):
    full = (1 << p)-1
    masks = set(range(1 << p))
    endpoint = 1
    for m in range(p):
        # Pull an output readout back through one XOR update.
        later = {a ^ (((a << 1) & full) | (a >> (p-1))) for a in masks}
        lost = masks - later
        assert later <= masks and len(lost) == len(later)
        order = min(a.bit_count() for a in lost)
        assert order == 1 << m.bit_count()
        assert endpoint in lost and endpoint.bit_count() == order
        assert endpoint == sum(1 << i for i in range(p) if i & m == i)
        checked += len(lost)
        endpoint ^= (endpoint << 1) & full
        masks = later
    assert masks == {0}
print(checked, 'distinct lost parity readouts across the five periods')
