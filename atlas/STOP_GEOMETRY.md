# Which one bit should a clock retain?

A controller has one unit of time to divide over a stream of transfers.
It learns whether the stream ends at each possible stop only after paying
for the transfers so far. It can also receive a single advance bit about
the endpoint. What distinction should that bit preserve?

For possible lengths **1, 10, 20, 40, 400**, the uniquely optimal split
(up to swapping bit labels) is **{1, 400} versus {10, 20, 40}**.

| Advance bit | Worst cost divided by informed cost |
|---|---:|
| Best short/long threshold | 71/33 ≈ 2.152 |
| Either extreme versus middle | 800/401 ≈ 1.995 |

The extreme pair spans a factor of 400. Once the first stop passes,
its one remaining possibility is known. The three middle endpoints
are comparatively close together. Every threshold leaves one group
with both a tenfold gap and at least a doubling. Grouping for the control
task can therefore favour a disconnected set of possible futures.

## General rule

Keep the [causal budget](CAUSAL_BUDGET.md) assumptions. Let x₀ = 0 and
x₁ < … < xₙ be the positive possible stopping lengths in one message
class. For each block from a to z, write its contribution as

    f(a,z) = (z−a)/(z+a).

Then the **exact minimax cost ratio R is the sum of these contributions**.
The unique optimal block shares are f(a,z)/R. Multiplying all lengths by
the same constant leaves them unchanged. Doublings contribute 1/3 each
after the first contribution of 1. Inserting a new stop between positive
a and z has its largest effect at √(az).

## Argument

The earlier block inequality reduces each interval between possible
stops to a cost (z−a)²/b for allocated time b. Uniform speed attains it.
A deterministic controller sees identical prefixes within a class, so
its block shares are fixed along that class's longest stream.

To test a proposed ratio cap r, multiply each share by r. The cumulative
heat Hⱼ in these scaled durations must be at most xⱼ². Let Sⱼ be their
cumulative duration and Fⱼ the sum of contributions through j.
For any positive D at least as large as every endpoint sum so far,

    Sⱼ ≥ Fⱼ + (xⱼ² − Hⱼ)/D².

The induction uses the previous bound at D = a+z. The new slack is a
square divided by the scaled share, (b−f(a,z))²/b, plus any slack from
increasing D. Equality forces every share to equal its contribution.
Hence r ≥ Sₙ ≥ R. Conversely those contributions give heat exactly xⱼ²
at every stop by telescoping, proving both attainment and uniqueness.

[Lean](StopGeometry.lean) proves the general real block result, geometric
midpoint and rational bit comparisons. The finite enumeration fixes the
first bit and includes the constant message. The Python checks separately
enumerate all 15 nonempty splits. The reduction from policies to blocks
is the argument above. No physical source or cost for the bit is assumed.

Run `atlas/check-stop-geometry.sh` and `python3 atlas/test_stop_geometry.py`.
