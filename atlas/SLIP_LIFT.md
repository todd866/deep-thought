# Switching without excess drag by sharing endpoint error

The [integer barrier](SLIP_SWITCH.md) depends on keeping every proposed
endpoint exactly on target. What if an entire family of possible motions
can vary continuously and intermediate endpoints can miss?

On 2n sites (n ≥ 2), let 0 < a < 3b. The opposite staggered motions
both have drag B = n(5a/9 + b). The integer single-site switching barrier
above B is D = 2(b − a/3). Measure an intermediate plan's error by the
**sum** of squared distances from each endpoint to its target on the
unit circle, in turns squared. There is no division by system size.

* Every continuous deformation between these motions incurs peak error
  at least 1/4, even with unlimited drag.
* There exists a continuous deformation with drag at most B throughout
  and peak error at most 1/4 + D²/[a(B+D)].
* Thus at fixed positive coefficients in this regime the infimum peak
  error under the drag cap converges to 1/4. This is a large-ring limit.
  The bounds need not coincide on a finite ring.

## Mechanism

Write xᵢ for unwrapped displacement after removing the alternating sign.
Local drag is a xᵢ² + b(xᵢ + 2xᵢ₊₁)². A target hit means xᵢ = 1/3 − kᵢ
for integer kᵢ. Each site going from −2/3 to 1/3 must pass −1/6, half
a turn from the target. Thus no path keeps every endpoint strictly
within half a turn. Every site must cross, possibly at different moments.

Take the integer sweep with peak B+D. Contract every displacement by
r = B/(B+D), interpolate each consecutive contracted pair linearly,
and include the initial contraction and final expansion. The contracted
vertices cost at most r²(B+D) ≤ B. Convexity controls the segments.

On each internal segment at most one site changes its integer. Charge
that site at most 1/4. The rest can use their unchanged integer as a
reference. At each vertex their combined squared deviation is bounded by
(1−r)² times the sum of the original squared displacements, at most
(1−r)²(B+D)/a. Convex interpolation preserves this estimate. The two
end segments need no exceptional site. This is why a distributed
adjustment can remove the extra drag while adding vanishing total
squared error beyond the unavoidable single-site contribution.

## Exact arithmetic example

For a=b=1, the following are peaks for this construction, rounded to six
decimals. The original cap is attained at the two ends.

| Sites | Extra drag | Peak summed squared error | Proven upper bound |
|---:|---:|---:|---:|
| 4 | 0 | 0.310000 | 0.650000 |
| 16 | 0 | 0.287461 | 0.379032 |
| 64 | 0 | 0.261796 | 0.284783 |

Run atlas/check-slip-lift.sh for the Lean audit and
python3 -B -m unittest atlas/test_slip_lift.py for rational checks at
all segment endpoints and rounding ties. Between ties the error is convex.

## Physical scope

The path parameter labels a family of unit-duration straight motions.
It does not describe a fluid or oscillator actually traversing that family
in physical time. Drag is evaluated per candidate motion. The model
charges nothing for changing a plan. The theorem grants coordinated
endpoint drift, and a hard tolerance below half a turn at every site
would rule out switching entirely. No thermal activation law follows.
