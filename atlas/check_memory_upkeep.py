"""Exact checks for a finite ladder that protects the reader powering it."""
from fractions import Fraction as Q
from itertools import product

P = Q(13, 88)
HOT = Q(2, 5)
R = Q(1, 4)
BITS = (0, 1)


def parity(w):
    return w.bit_count() % 2


def shift(w, b):
    return (2*w + b) % 16


def maintain(L, n, h, w, spare):
    if n == h == 0:
        return n, h, spare, w
    if n == L and h:
        return n, h, w, spare
    return n + 2*h-1, 1-h, w, spare


def local():
    for L in (0, 1, 4, 8):
        for state in product(range(L+1), BITS, range(16), range(16)):
            n, h, w, s = state
            out = maintain(L, *state)
            assert out[0]+out[1] == n+h and 0 <= out[0] <= L
            assert maintain(L, *out) == state
    for w in range(16):
        assert {parity(shift(w, b)) for b in BITS} == set(BITS)
        for b, e in product(BITS, range(16)):
            assert shift(w, b) ^ shift(w ^ e, b) == shift(e, 0)
        for z in BITS:
            assert {z ^ parity(shift(w, b)) for b in BITS} == set(BITS)
    for start in range(16):
        words = set()
        for fresh in range(16):
            e = fresh ^ start
            out = []
            for _ in range(4):
                out.append(parity(e))
                e = shift(e, 0)
            assert e == 0
            words.add(tuple(out))
        assert len(words) == 16
    print("Reversal, parity renewal, timing and four independent startup errors")


def outcomes(r, x):
    # Enumerate raw inputs. Damage is a downward maintenance attempt
    # at zero. All attempts at positive levels leave the queue intact.
    u = d = s = Q(0)
    for enable, leak, hot, digit in product(BITS, repeat=4):
        prob = Q(1)
        for value, bias in zip((enable, leak, hot, digit), (P, r, HOT, x)):
            prob *= bias if value else 1-bias
        if not enable:
            continue
        delta = 2*hot-1 if leak else hot-digit
        if delta == 1:
            u += prob
        if delta == -1:
            d += prob
            if leak:
                s += prob
    return u, d, s


def mature(L, law):
    u, d, s = law
    # Solve backwards for successive differences, then the floor.
    gap = [Q(0)]*(L+1)
    for i in reversed(range(L)):
        gap[i] = (1+u*gap[i+1])/d
    E = [(1+u*gap[0])/s]
    for i in range(L):
        E.append(E[-1]+gap[i])
    assert E[0]*s == sum((u/d)**j for j in range(L+1))
    assert E == before(E, law)
    return E


def before(E, law):
    u, d, s = law
    return [1 + u*E[min(i+1, len(E)-1)] + d*E[max(i-1, 0)]
            + (1-u-d)*v - (s*v if i == 0 else 0)
            for i, v in enumerate(E)]


def cycle(L, r):
    # Work directly on the error word e. Conditional on a fixed parity
    # error the restored digit is Bernoulli 1/4 or 3/4, never 1/2.
    good, bad, early = [outcomes(r, x) for x in (Q(1, 4), Q(3, 4), Q(1, 2))]
    assert early[0]/early[1] == Q(2, 3)
    assert good[0]/good[1] == 2*(3+r)/(3*(1+3*r))
    E = mature(L, good)
    states = {0: E}
    def word(e):
        if e not in states:
            states[e] = before(word(shift(e, 0)), bad if parity(e) else good)
        return states[e]
    for e in range(16):
        word(e)
    # The independent calculation only keeps the age since damage.
    age = E
    for _ in range(4):
        age = before(age, early)
    for i, v in enumerate(age):
        assert sum(row[i] for row in states.values()) == 16*v
    B = mature(L, early)
    assert B[0] == 3*(1-Q(2, 3)**(L+1))/early[2]
    return age[0], B[0]


def finite():
    u, d, s = outcomes(R, Q(1, 4))
    assert (u/P, d/P, s/P) == (Q(13, 40), Q(21, 80), Q(3, 20))
    a = d/u
    H, B, T, L = 10**11, 280000000, 10**9, 320
    N = 2**18
    gap = N*(u-d) - L
    assert gap > 0 and gap**2/(2*N) > 8
    assert (1-P)**4 * (1-a-Q(3, 8)**8) > Q(1, 10)
    count = 512*(N+4)+4
    assert count < 135000000
    prob = Q(7, 15)
    assert 2*((T-B)*prob-count)**2/(T-B) > 40
    delta = Q(3, 8)**40 + H*(Q(1, 2**90) + Q(32000000, 2**128))
    timely = delta + Q(3, 8)**40 + Q(9, 10)**512 + (H+1)*a**L
    b, c, s = outcomes(R, Q(1, 2))
    for floor, top in ((1, 0), (0, 1), (0, 0)):
        assert b*(1-top) - c*(1-floor) - 5*s*floor/2 <= -P/8
    gap = (H-T)*prob*P/8 - L - 5*150000000
    assert gap > 0 and 2*gap**2/(36*(H-T)) > 5000
    premature = delta + Q(3, 8)**40
    assert timely + premature < Q(1, 10**15)
    print(f"Combined failure bound {float(timely + premature):.5g}")


def main():
    local()
    finite()
    print("Upkeep share | capacity | mean writes between queue replacements (fixed rule)")
    for r in (R, Q(3, 7), Q(1, 2)):
        for L in (1, 4, 16, 32, 64, 128, 320):
            real, early = cycle(L, r)
            print(str(r), L, f"{float(real):.6g}", f"{float(early):.6g}")
    print("All error words agree exactly with four delayed fair steps")


if __name__ == "__main__":
    main()
