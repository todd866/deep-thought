"""Direct finite permutation checks for the autonomous instruction ring."""
import unittest
from itertools import product

from test_hidden_queue import write, finish


def tick(world):
    code, src, reg = world
    inst = code[0]
    op = inst if inst in "AZR" else ("AZR", "RAZ")[src[0]][int(inst)]
    reg = finish(reg, 1, 0) if op == "R" else write(reg, int(op == "A"))
    if inst == "2":
        src = src[1:] + (src[0] ^ reg[1],)
    return op, (code[1:] + inst, src, reg)


class OrderTransfer(unittest.TestCase):
    def test_permutation_including_unprepared_registers(self):
        for k in range(4):
            code = "AZ" + "012"*k + "R"
            worlds = {(code[i:]+code[:i], src, reg)
                      for i in range(len(code))
                      for src in product(range(2), repeat=k)
                      for reg in product(range(2), repeat=k+3)}
            self.assertEqual({tick(w)[1] for w in worlds}, worlds)

    def test_transfer(self):
        for k in range(10):
            code = "AZ" + "012"*k + "R"
            seen = set()
            for bits in product(range(2), repeat=k):
                w = code, bits, (0,)*(k+3)
                trace = ""
                for _ in range(len(code)):
                    op, w = tick(w)
                    trace += op
                self.assertEqual(trace, "AZ" + "".join(("AZR", "RAZ")[b] for b in bits) + "R")
                self.assertEqual(w[:2], (code, (0,)*k))
                self.assertEqual(w[2][-2:], (0, 0))
                self.assertEqual(sum(w[2]) % 2, 0)
                self.assertEqual(not any(w[2]), all(bits))
                if k and all(bits):
                    again = w
                    for _ in range(len(code)):
                        _, again = tick(again)
                    self.assertTrue(any(again[2]))
                seen.add(w[2])
            self.assertEqual(len(seen), 2**k)


if __name__ == "__main__":
    unittest.main()
