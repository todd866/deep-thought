# Arbitrarily long waits with no last registration

[Lean](GrazingClock.lean) · [Compact return theorem](GAP_BOUNDARY.md)

Take the compact connected cylinder of pairs (v, θ), with 0 ≤ v ≤ π
and phase θ modulo 2π. Each step adds v to θ and leaves v unchanged.
Subtraction reverses the step. The signal is −sin θ, and every sampled
value at or above zero registers, including repeated values. A registration
is a sample satisfying the rule, not necessarily a threshold crossing.

Every registering state has a next registration. At zero speed it
registers again immediately. At positive speed the silent semicircle
cannot contain consecutive steps indefinitely.

For any integer n ≥ 1 choose v = π/n and θ = −v/2. The two endpoints
read sin(π/(2n)) > 0 and the intervening n readings are negative.
The gap is exactly n+1. Both endpoints are strictly above threshold in
every finite example. The limiting state has v = θ = 0 and registers
at every step. The first-return time jumps from arbitrarily large
values to one. The gaps vary across orbits, with no slowing along an orbit.

## An observable constraint

For a gap of d ≥ 2 steps let M be the larger of the endpoint signals.
Lean verifies M ≤ v and (d−2)v < π. The intermediate samples occupy
one silent semicircle. Each endpoint is within one angular step of
its edge, which bounds its sine magnitude. Hence

    M ≥ ε > 0  implies  d < 2 + π/ε.

For example, at 1% of unit amplitude at either endpoint, the gap is at
most 316 steps. This concerns endpoints of consecutive registrations under
the original zero threshold. Raising the threshold or missing samples
changes which registrations are consecutive.

## What changed

The earlier theorem required both binary outcomes to be locally stable.
Here the signal is continuous and the registration set is closed but
not open. The Lean file uses the earlier definitions to prove both
unbounded gaps and equality of the return domain with the registration
set. This pinpoints the missing hypothesis. A connected state space
with a sharp detector can behave differently from a binary tape.

This is a sampled oscillator with an assumed step order. It gives a
model-specific test and no claim about actual spacetime or the origin
of microscopic ordering.

Run `atlas/check-grazing-clock.sh` for the 11-statement axiom audit.
