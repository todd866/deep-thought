# Half a dimension survives a complete visible history

Fix any bi-infinite visible sequence in the [smooth shift](SILENT_SHIFT.md).
Consider the set of initial points produced by the base-four encoding
as the hidden sequence varies freely. This is the encoded fibre. Other
points of the ambient plane are outside the claim.

Let N(r) be the minimum number of sets of diameter at most r covering
that fibre, using the maximum of the two coordinate distances. Arbitrary
overlaps and irregular shapes are allowed. Lean verifies

    N(16^(−n)) = 4^n
    1/16 ≤ r N(r)² ≤ 16       for 0 < r ≤ 1.

The second inequality places N(r) between r^(−1/2)/4 and 4 r^(−1/2).
Taking logarithms and dividing by log(1/r) gives box-counting dimension
1/2 in the limit. This last limit is a paper deduction from the verified
inequalities. It is a scaling exponent, not a fractional number of
physical axes or a claim of topological dimension.

## Where the exponent comes from

Each refinement reveals one hidden past bit and one hidden future bit.
At distance at most 16^(−n), two points agree on the n nearest hidden
bits in each direction, and conversely. The [precision gap](SILENT_PRECISION.md)
gives separation. A reflected copy of the coordinate estimate handles
the past, with a factor of four because of the sampling phase.

All 4^n combinations occur. Grouping by those labels gives a cover.
Choosing one point per label forces every admissible cover to use at
least as many sets. Monotonicity controls the intervening scales.

The result is independent of the visible sequence. It depends on the
chosen encoding, metric and observation schedule. Arbitrarily many
unobserved bits can coexist with a small geometric dimension.

[Ten Lean theorems](SilentCover.lean) · Run `atlas/check-silent-cover.sh`.
See `cells`, `realise`, `upper`, `lower`, `exactScale` and `bracket`.
