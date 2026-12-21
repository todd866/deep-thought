# The quarter-turn-squared bound is attained on finite rings

For 2n sites, n ≥ 2 and b/3 ≤ a < 3b, the least peak summed squared
endpoint error for a continuous deformation between the two staggered
motions at or below their common drag is **exactly 1/4 turns²**.
This corresponds to one half-turn error. See exact_error in SlipGate.lean.

The [earlier construction](SLIP_LIFT.md) shrank the whole ring slightly.
That proof works for all 0 < a < 3b and approaches the bound with size.
The new path attains the bound at every size in the stated range. The
earlier numerical table described one path, not an optimum. Increasing
dimension is unnecessary here.

## How it works

Each exact winding plan is the centre of a closed Euclidean ball of
radius 1/2 in unwrapped displacement coordinates. Every point in such
a ball has total squared circular error at most 1/4. Two centres differing
by one turn at one site have balls meeting at their midpoint. Intersect
each ball with the quadratic drag sublevel set. Both constraints are
convex, so any two surviving contact points in one ball can be joined
by a straight segment, even when the centre itself exceeds the drag cap.

Take the [integer sweep](SLIP_SWITCH.md) with baseline B = n(5a/9+b)
and λ = b−a/3. Successive centre costs are B plus either 0 and λ or
λ and 2λ, in either order. At a contact point, the drag is the mean
of the two costs minus (a+5b)/4, by the quadratic midpoint identity.
The largest contact drag is therefore

    B + 3λ/2 − (a+5b)/4 = B + (b−3a)/4.

This proves the threshold for this construction. Joining consecutive
contacts skips the expensive centres. At most two sites are off target
on a segment, since the two contacts depart from the same centre along
single coordinate axes. At a contact exactly one site is half a turn
off target. The intermediate value theorem forces that error somewhere
on every continuous switch. The Lean proof uses membership in a common
ball and does not need a separate count of off-target sites.

## Searching below the threshold

The independent Python check explores all integer centres connected by
permitted midpoint contacts. It tries both unit moves at every site,
without a winding cutoff. Positive a bounds all coordinates at permitted
midpoints, so the search terminates. It uses 36 times the original drag
in integer arithmetic. The counts refer to connected balls, including
balls whose own centres cannot be visited under the cap.

| Sites | a=99, b=300 | a=100, b=300 | a=101, b=300 |
|---:|---:|---:|---:|
| 4 | 3 | 7 | 7 |
| 6 | 4 | 17 | 17 |
| 8 | 5 | 38 | 38 |
| 12 | 7 | 140 | 140 |

Below the threshold in the tested cases only the starting centre and
its single vacancies were accessible. The [threshold theorem](SLIP_THRESHOLD.md) now rules out switching
for all such rings and continuous paths, and gives the sharp extra drag.
The detailed component counts above remain numerical observations.

These paths deform plans. Charging for executing the deformation or
constraining the rate of change would require a separate physical model.
Run atlas/check-slip-gate.sh and python3 -B -m unittest atlas/test_slip_gate.py.
