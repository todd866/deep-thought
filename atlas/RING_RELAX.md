# When a local phase correction locks the ring

The [static threshold](PHASE_SLACK.md) says which settings exist.
Here the targets are given and the phases move. One synchronous rule
reaches a readable setting from every initial profile in a compatible
winding sector, with a sharp condition on that sector.

Measure angles in half turns. Let x be a real lift of the phases around
m sites, so x(i+m) = x(i) + 2k for an integer winding k. The periodic
target g(i) is 0 for skip and 1 for swap. Each vertex moves halfway
towards the phase that would satisfy its outgoing comparison.

    e(i) = x(i+1) − x(i) − g(i)
    x'(i) = x(i) + e(i)/2
    e'(i) = (e(i) + e(i+1))/2

The winding stays fixed. The sum of the residuals stays at 2k − Σg.
The squared residual sum decreases by exactly one quarter of the sum
of squared differences between neighbouring residuals. Therefore some
finite step makes those differences arbitrarily small. Summing along the
ring then puts every residual near the common mean. Once they all lie
inside a symmetric window they stay inside it by convexity.

**Every lifted error eventually stays strictly below r in magnitude
if and only if |2k − Σg| < mr.** This is the Lean theorem `circuit`.
For an odd number of swaps, the nearest windings give a mismatch of one
half turn. Equality at the static threshold allows a boundary setting
but leaves no strict reserve.

## Identical readings, different futures

On 28 switches choose one swap target and a 7° window. Compare two
initial residual profiles in degrees.

| Initial lifted errors | Winding | Mean | First permanent entry |
|---|---:|---:|---:|
| 90, 90, 0, then zeros | 1 | 6.43° | Step 492 |
| 90, 90, 360, then zeros | 2 | 19.29° | Never |

Both give identical initial circular readings. With the same starting
vertex, all vertex phases also agree modulo a full turn. The extra turn
changes the next update. The first profile's maximum falls from 7.00588°
to 6.99864° between steps 491 and 492. The second profile cannot fit
inside the lifted window because its mean exceeds the bound.

The controller uses signed unwrapped differences. It needs a physical
way to retain the turn count or a choice of lift. A device given only
the circular readings cannot distinguish these initial states. If every
initial error is strictly within a half turn, averaging preserves that
range and the principal differences suffice. The theorem concerns
lifted errors, so failure of its test alone cannot exclude temporary
success for a wrapped readout. This dissipative model assumes the
program, coupling and update clock. It does not derive their origin.

[Lean source](RingRelax.lean) includes a separate four-site example
in `aliasControl`. Run `sh atlas/check-ring-relax.sh` for the proofs
and `python3 -B atlas/check_ring_relax.py` for the 28-site example.
The script checks the first entry with exact integer arithmetic through
step 600. Persistence thereafter follows from the theorem.
