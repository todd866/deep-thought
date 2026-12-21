"""Independent checks on cycle counts, wiring and exclusion of self-links."""
from collections import Counter
from itertools import permutations
import unittest


def matching(xs):
    if not xs:
        yield {}
        return
    a = xs[0]
    for b in xs[1:]:
        for tail in matching(tuple(x for x in xs if x not in (a, b))):
            yield {**tail, a: b, b: a}


def paired_lengths(p):
    seen = set()
    counts = Counter()
    for a in range(len(p)):
        if a in seen:
            continue
        start = len(seen)
        while a not in seen:
            seen.add(a)
            a = p[a]
        counts[len(seen)-start] += 1
    return all(n % 2 == 0 for n in counts.values())


def network(b, u, n):
    # Wire up disjoint arms directly. There is no phase register.
    site, link, display = {}, {}, {}

    def pair(table, x, y):
        table[x], table[y] = y, x

    for a in b:
        pair(site, (a, 0), (b[a], 0))
        display[a, 0] = None
        prev = (b[a], 0)
        for i in range(1, n+1):
            pair(link, prev, (a, i))
            pair(site, (a, i), (a, -i))
            display[a, i] = display[a, -i] = a
            prev = (a, -i)
        pair(link, prev, (u[a], -n))
    return site, link, display


class PairProgram(unittest.TestCase):
    def test_all_programs_through_eight(self):
        for m in range(2, 9, 2):
            xs = tuple(range(m))
            pairs = list(matching(xs))
            actual = {tuple(b[u[a]] for a in xs) for b in pairs for u in pairs}
            expected = {p for p in permutations(xs) if paired_lengths(p)}
            self.assertEqual(actual, expected)

    def test_wires(self):
        for m in (2, 4, 6):
            pairs = list(matching(tuple(range(m))))
            for b in pairs:
                for u in pairs:
                    for n in (1, 2, 5):
                        site, link, label = network(b, u, n)
                        self.assertEqual(len(site), m*(2*n+1))
                        for x in site:
                            self.assertEqual(label[site[x]], label[x])
                            for p in (site, link):
                                self.assertNotEqual(p[x], x)
                                self.assertEqual(p[p[x]], x)
                        for a in b:
                            x = (a, 0)
                            log = []
                            for _ in range(2*n+1):
                                x = link[site[x]]
                                log.append(label[x])
                            self.assertEqual(log, [a]*n + [u[a]]*n + [None])
                            self.assertEqual(x, (b[u[a]], 0))

    def test_arbitrary_links_at_capacity(self):
        # Name the fully occupied blank sites first. Pair consecutive ports
        # at every site. Exhaust the other pairing without assuming any arms.
        for m, n in ((2, 1), (2, 2), (4, 1)):
            ports = tuple(range(m*(2*n+1)))
            accepted = 0
            for link in matching(ports):
                step = [link[x ^ 1] for x in ports]
                label = {x//2: None for x in range(m)}
                paths = []
                for a in range(m):
                    x = a
                    path = []
                    for _ in range(2*n+1):
                        x = step[x]
                        path.append(x)
                    paths.append(path)
                if not all(label.setdefault(x//2, a) == a
                           for a, path in enumerate(paths) for x in path[:n]):
                    continue
                accepted += 1
                u = [label[path[n]//2] for path in paths]
                for a, path in enumerate(paths):
                    self.assertNotEqual(u[a], a)
                    self.assertEqual(u[u[a]], a)
                    self.assertEqual([label[x//2] for x in path[n:2*n]], [u[a]]*n)
                    self.assertEqual(path[-1], u[a] ^ 1)
            self.assertGreater(accepted, 0)
