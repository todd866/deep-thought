"""Exercise a fully populated message ring, including its initial in-flight dials."""
import unittest
from test_relay_stream import step
from test_two_marks import recode


def orbit(k):
    states = [(0,)*k]
    for _ in range(3**k-1):
        states.append(step(states[-1]))
    return states


def tick(k, primary, copies, ring, bits):
    n, modulus = k-1, 2*k+1
    out = list(ring)
    for i in range(n):
        out[-i] = (out[-i]-recode(i, copies[i][-1])) % modulus
        out[i] = (out[i]+recode(i, primary[i])) % modulus
    read = (out[n]+recode(n, primary[n])) % modulus
    bits ^= (read == 0) + 2*(read == 2*k)
    # The endpoint adds and immediately removes the same digit.
    return out[-1:] + out[:-1], bits, read


class Echo(unittest.TestCase):
    def test_ring(self):
        for k in range(2, 8):
            n, period = k-1, 3**k
            states = orbit(k)
            copies = [states[(-2*(n-i)) % period][:i+1] for i in range(n)]
            # Use j=2n for the returning slot at zero. Before stage j at time zero, a message launched at -j has
            # only the lower-index contributions still to be cancelled.
            ring = [sum(recode(i, states[i-j][i]) for i in range(min(j, 2*n+1-j)))
                    for j in [2*n, *range(1, 2*n)]]
            start = ring[:], copies[:]
            bits = 0
            for t in range(2*period):
                primary = states[t % period]
                self.assertEqual(ring[0], recode(0, copies[0][-1]))
                ring, bits, read = tick(k, primary, copies, ring, bits)
                copies = list(map(step, copies))
                self.assertEqual(read == 0, (t-n) % period == 0)
                self.assertEqual(read == 2*k, (t-n) % period == period//2)
                if (t+1) % period == 0:
                    self.assertEqual((ring, copies), start)
                    self.assertEqual(bits, 3 if t+1 == period else 0)

    def test_wrong_phase(self):
        # Delaying by one tick too few changes the first returning digit.
        states = orbit(3)
        self.assertNotEqual(recode(0, states[0][0]), recode(0, states[1][0]))


if __name__ == "__main__":
    unittest.main()
