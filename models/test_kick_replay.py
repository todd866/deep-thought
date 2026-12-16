"""Independent exhaustive checks for physical-kick endpoint ambiguity."""
import itertools
import unittest

if __package__:
    from .kick_replay import components, endpoints, preparations
else:
    from kick_replay import components, endpoints, preparations


def _label_by_orbit(state, n, gap):
    """First-row parities on the shift orbits used by the ring control."""
    step = 2 ** ((gap & -gap).bit_length() - 1)
    seen, labels = set(), []
    for start in range(n):
        if start in seen:
            continue
        orbit, site = [], start
        while site not in orbit:
            orbit.append(site)
            seen.add(site)
            site = (site + step) % n
        labels.append(sum(state[site] for site in orbit) % 2)
    return tuple(labels)


def _partition(states, key):
    groups = {}
    for state in states:
        groups.setdefault(key(state), set()).add(state)
    return frozenset(frozenset(group) for group in groups.values())


class PhysicalKickReplayTests(unittest.TestCase):
    def test_power_two_ring_parities(self):
        # This is an independent expected partition.  It does not use the
        # endpoint simulator or its transition function.
        for n in (1, 2, 4):
            states = preparations(n)
            for gap in range(1, 13):
                actual = components(n, gap)
                if gap % 3:
                    expected = frozenset((frozenset(states),))
                else:
                    expected = _partition(
                        states, lambda state, n=n, gap=gap:
                        _label_by_orbit(state, n, gap))
                self.assertEqual(actual, expected, (n, gap))

    def test_odd_three_site_control(self):
        states = preparations(3)
        # At gap five the two independent invariants are relative first-row
        # parities.  The global complement is invisible to the kick histories.
        expected = _partition(states,
                              lambda state: (state[0] ^ state[1],
                                             state[1] ^ state[2]))
        actual = components(3, 5)
        self.assertEqual(actual, expected)
        self.assertEqual(sorted(map(len, actual)), [16, 16, 16, 16])

    def test_exact_one_is_a_stricter_control(self):
        optional = components(2, 1)
        exact = components(2, 1, required=True)
        self.assertEqual(sorted(map(len, optional)), [16])
        self.assertEqual(sorted(map(len, exact)), [8, 8])
        self.assertEqual(set().union(*exact), set(preparations(2)))

    def test_direct_final_parity(self):
        for n, gap in itertools.product((1, 2, 3, 4), (3, 6, 9, 12)):
            for start in preparations(n):
                target = _label_by_orbit(start, n, gap)
                for z in endpoints(start, n, gap):
                    self.assertEqual(_label_by_orbit(z, n, gap), target)

    def test_invalid_requests(self):
        for n, gap in ((0, 1), (True, 2), (9, 1), (1, 0), (1, 65)):
            with self.assertRaises(ValueError):
                components(n, gap)
        with self.assertRaises(ValueError):
            endpoints((0, 2), 1, 3)
        with self.assertRaises(ValueError):
            endpoints((0, 0), 1, 3, required=1)

    def test_endpoint_records_have_bounded_histories(self):
        # Each start has one clean history and 2n possible kick histories.
        # This guards the physical fault model without relying on a rank
        # calculation.
        for n, gap in itertools.product((1, 2, 4), (1, 3, 5)):
            for state in preparations(n):
                self.assertEqual(len(endpoints(state, n, gap)), 2 * n + 1)
                self.assertEqual(len(endpoints(state, n, gap, required=True)),
                                 2 * n)


if __name__ == "__main__":
    unittest.main()
