"""Check words and common direction bits without relying on the Lean proofs."""
from itertools import product
import unittest

from atlas.test_pair_program import matching, network


def common_bit(b, settings):
    # B pairs consecutive labels, so enumerate one bit per pair.
    for bits in product((0, 1), repeat=len(b)//2):
        tag = [bits[i//2] ^ (i % 2) for i in b]
        if all(tag[x] == tag[b[u[x]]] for x in b for u in settings):
            return True
    return False


def mirror_reachable(b, settings):
    for x in b:
        seen, stack = {x}, [x]
        while stack:
            y = stack.pop()
            for u in settings:
                z = b[u[y]]
                if z == b[x]:
                    return True
                if z not in seen:
                    seen.add(z)
                    stack.append(z)
    return False


def compile_word(word):
    k = len(word)
    a = next(i for i in range(k) if word[i] != word[k-1-i])
    cells = list(product(range(2), range(k)))
    b = {(q, i): (1-q, -i % k) for q, i in cells}
    settings = {}
    for c in set(word):
        u = {}
        for q, i in cells:
            j = k-1-i
            mark = c == word[a] and a in (i, j)
            u[q, i] = (q if mark else 1-q, j)
        settings[c] = u
    return b, settings


class SwitchWord(unittest.TestCase):
    def test_criterion_and_palindromes(self):
        words = [w for n in range(1, 8) for w in product(range(2), repeat=n)
                 if w == w[::-1]]
        for m in (2, 4, 6):
            b = {x: x ^ 1 for x in range(m)}
            for settings in product(matching(tuple(b)), repeat=2):
                self.assertEqual(common_bit(b, settings), not mirror_reachable(b, settings))
                for w in words:
                    for x in b:
                        y = x
                        for c in w:
                            y = b[settings[c][y]]
                        self.assertNotEqual(y, b[x])

    def test_nonpalindromes(self):
        for n in range(2, 9):
            for word in product("ABC", repeat=n):
                if word == word[::-1]:
                    continue
                b, settings = compile_word(word)
                for p in (b, *settings.values()):
                    self.assertTrue(all(p[x] != x and p[p[x]] == x for x in b))
                y = (0, 0)
                for c in word:
                    y = b[settings[c][y]]
                self.assertEqual(y, b[0, 0])

    def test_switch_only_terminal_links(self):
        b, settings = compile_word("AAB")
        for n in (1, 2, 5):
            nets = {c: network(b, u, n) for c, u in settings.items()}
            site, link, label = nets["A"]
            sr, lr, dr = nets["B"]
            self.assertEqual((site, label), (sr, dr))
            self.assertTrue(all(link[z] == lr[z] for z in link if z[1] != -n))
            start = ((0, 0), 0)
            for sequence, expected in (("AAB", site[start]), ("ABA", start)):
                x = start
                for c in sequence:
                    for _ in range(2*n+1):
                        x = nets[c][1][site[x]]
                    self.assertIsNone(label[x])
                self.assertEqual(x, expected)
