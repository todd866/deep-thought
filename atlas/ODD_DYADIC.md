# Every finite phase inside any positive time window

For the [completed wave](ODD_ROOTS.md), label m applications of the
unique 2ᵇ-th root of the update by the number m/2ᵇ. Doubling the numerator
and denominator preserves the state. This assigns a consistent algebraic
meaning to nonnegative dyadic times.

[Lean](OddDyadic.lean) checks a consequence for any fixed observation
depth and any starting state. If the prefix has period P, every block
of P consecutive samples on any one dyadic grid visits all P allowed
prefix states exactly once. In any open interval with nonnegative left
endpoint there is a grid fine enough to contain such a block.

For example, the prefix through site 16 has period 105. At grid spacing
1/2²⁰ the first 105 positive samples visit all its allowed states before
0.000101 ordinary updates. A deeper observer may need a finer grid.
This is a statement about allowed frames of the prepared wave, excluding
arbitrary binary patterns.

## Why

At this depth one fractional step adds the inverse of 2ᵇ modulo P.
That inverse exists because P is odd. It generates the entire cycle.
Finer grids sample the same cycle in different orders.

Suppose a real-valued reading changes arbitrarily little when enough of
the state is held fixed. Suppose also that from one starting point its
value approaches the initial reading as positive dyadic time tends to
zero in the ordinary real metric. Pick any target state. A sufficiently
short time window still contains a visit matching any requested prefix
of the target. The reading then lies arbitrarily close to both the
initial and target readings. Lean proves they must coincide (rigidity).

This rules out interpreting the fractional labels as ordinary durations
for any nonconstant continuous reading on this state space. No claim
about the speed of a physical system follows. A model with extra states
between recorded updates would require a separate analysis.

Run atlas/check-odd-dyadic.sh with the highdimensional checkout as its
optional argument. It uses the pinned wave sources at df1ba57b8.
