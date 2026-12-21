# Zero box dimension can hide a whole infinite binary sequence

Keep the same smooth reversible plane map and the same binary threshold.
Read every even step. At odd steps 2k+1, read everything except the
positions where k is a nonnegative perfect square. Thus the missed
updates start at 1, 3, 9, 19, 33. Fix all the readings actually made.

Every assignment of bits to the missed updates gives a distinct compatible
initial point. There are uncountably many such points. Yet the compatible
set within the [encoded shift](SILENT_SHIFT.md) has box dimension zero.

## Exact count for any fixed schedule

Let P be the set of skipped odd-step indices k. At diameter 16^(−n)
in the maximum coordinate distance, the minimum cover size is

    N(16^(−n)) = 2^m(n),    m(n) = number of k in P with −n ≤ k < n.

Each unfixed position in the window independently doubles the count.
Two compatible points are within this distance exactly when all those
positions agree. The Lean proof gives a cover and a matching lower
bound for arbitrary finite covers. It applies for any fixed values
of the measured bits.

## Why the dimension vanishes

For square indices m(j²) = j. The cover count still grows without bound,
but its logarithm grows only on the order of the square root of n.
Lean verifies that m(n)/(4n) tends to zero. This ratio is precisely
log N(r) / log(1/r) at r = 16^(−n) for n positive.

For any intermediate r between 16^(−n−1) and 16^(−n), monotonicity
bounds the ratio between zero and m(n+1)/(4n). The resulting limit
at all scales is a paper deduction. The [even-only schedule](SILENT_COVER.md)
gave dimension 1/2. Only the sampling schedule changed.

Dimension measures the growth rate of distinguishable regions.
A zero rate here leaves infinitely many independent binary choices.
The setup assumes exact initial real coordinates. It makes no claim
about finite physical storage or spontaneous randomness.

[Eight Lean theorems](SilentMask.lean) · Run `atlas/check-silent-mask.sh`.
See `exactCount`, `squareCount`, `arbitrary` and `sparseRate`.
