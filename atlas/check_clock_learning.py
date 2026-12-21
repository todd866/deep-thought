"""Numerical illustration of ClockLearning, using small modular powers."""
def estimates(k, stop):
    best = 0
    for s in range(stop):
        p = 2**(s+1) + 1
        reading = (2**s * pow((p+1)//2, k, p)) % p
        guess = max(0, s - (reading.bit_length()-1))
        best = max(best, guess)
        yield s, reading, guess, best


if __name__ == '__main__':
    for k in range(129):
        for s, reading, guess, best in estimates(k, 132):
            assert (guess == k) == (best == k) == (s >= k)
            assert best <= min(k, s)
            if k == 60 and (s == 0 or best != prev):
                print('stage', s, 'new lower bound', best)
            prev = best
    for a, b, length in [(0, 60, 3), (4, 844, 7)]:
        assert list(estimates(a, length)) == list(estimates(b, length))
