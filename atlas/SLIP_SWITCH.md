# A global change at fixed peak cost

In the [drag model](SLIP_DRAG.md) take 2n sites, n ≥ 2, on a ring.
Let 0 ≤ a < 3b and λ = b − a/3. Write a plan as integer windings
kᵢ, with displacement (−1)ⁱ(1/3 − kᵢ) in turns. Each proposal
changes one site's integer by any amount. Charge a plan its straight
unit-duration drag, summed over the ring.

**Theorem.** The two opposite staggered plans 1010… and 0101… both
minimise drag at n(5a/9 + b). A finite sequence of proposals connects
them with every plan within E of that minimum if and only if E ≥ 2λ.

The plans differ at every site. Doubling the ring doubles the minimum
total drag while leaving the additional peak cost unchanged. The relative
barrier therefore tends to zero. The absolute barrier also tends to zero
as a approaches 3b from below, where [the critical model](SLIP_RELAX.md)
admits every pattern without neighbouring ones.

## Why the threshold is sharp

Set J = 4b/λ ≥ 4. Twice the excess divided by λ is a sum over neighbours
of the symmetric expression

    L(x,y) = (J−3)[x(x−1)+y(y−1)] + J(x+y)(x+y−1) + 1−x−y.

The original drag is directional. The difference after rescaling and
centering is a telescoping potential, verified in identity and whole.
Each L is nonnegative on integer arguments.

* Below four units of L, no odd site can be the first to leave zero.
  A jump outside {0,1} would cost at least two units on each incident
  link. A jump to one requires both even neighbours to have been zero,
  since each neighbouring integer must be cheap next to both zero and
  one. Those two distinct vacancies already cost four units before the
  jump. This explains the exclusion of the two-site ring.
* Remove the first even one. Remove the next even one and fill the
  intervening odd site. Repeat around the ring, then fill the last odd
  site. No ones touch. Each missing one relative to the staggered plan
  costs λ, and at most two are missing at once.

## Scope

The proof concerns the maximum drag of a proposed route. The sequence
orders revisions before execution. Its length, the work of revision,
thermal noise, and memory lifetime are separate questions. Simultaneous
multi-site changes are outside the theorem. An unrestricted simultaneous
swap would have zero excess. The model gives a precise reason to examine
which changes physical dynamics permit before inferring stability.

Run atlas/check-slip-switch.sh for the Lean audit. The final theorem
barrier uses the original directional drag and arbitrary integer updates.
atlas/test_slip_switch.py independently searches bounded integers −2…3
using nine times the raw drag with exact integer arithmetic. It checks
25 combinations spanning 4…12 sites including the critical ratio, and a
two-site exception. The critical case in this search is outside barrier.
