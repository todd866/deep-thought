# One fixed sampling schedule with no single box dimension

Keep the smooth reversible shift, the initial encoding and one fixed
observation schedule. In the set of encoded states compatible with the
record, the lower box dimension is zero and the upper is one-half.
Every intermediate exponent recurs arbitrarily closely at arbitrarily
fine scales. This holds for every assignment of observed values.

## The schedule

Read every even update. For odd updates indexed by k, form nested
windows [−R, R) of integer indices with radii 1!, 2!, 3!, 4!, …
Read the innermost window. Skip the newly added indices from 1! to
2!, read those from 2! to 3!, and continue alternating. The schedule
is specified in advance relative to the chosen time origin. It does
not change as the observer improves measurement resolution.

## What oscillates

At diameter r = 16^(−n), the [mask theorem](SILENT_MASK.md) gives
the minimum cover count N(r) = 2^m, where m is the number of missed
odd indices in [−n,n). Thus the exponent log N(r) / log(1/r) equals
m/(4n) for n positive. Each new factorial band dominates all earlier
ones. At successive endpoints the exponent approaches zero and
one-half alternately. Increasing n by one adds at most two missed
indices. This prevents the upward crossings from skipping any fixed
intermediate interval at sufficiently fine scales.

Lean proves the endpoint oscillations, intermediate crossings and
nonconvergence. For intermediate diameters between 16^(−n−1) and
16^(−n), the exponent lies between zero and (n+1)/(2n) by monotonicity
of the cover count. This last paper deduction extends the lower and
upper limits to all scales.

The number of distinguishable regions never decreases as resolution
improves. Its logarithmic growth rate oscillates. The construction
concerns a conditional set of encoded states, with no change in the
dimension of the ambient plane or the microscopic update law.

[Twelve Lean theorems](SilentBands.lean) · Run `atlas/check-silent-bands.sh`.
See `oscillates`, `increment`, `intermediate` and `noLimit`.
