# An internal clock with a locality cost

In the [rotor cascade](SLIP_CASCADE.md), take a snapshot and locate the
rightmost rotor whose height is neither 2 nor 5. Its one-based position,
or zero if none exists, is exactly the number of completed updates from
the pulse through the first N updates. The result holds for all four
prepared phases at each site. Earlier disturbed sites may become neutral.

## One law on the original phase space

[SlipFront.internal](SlipFront.lean) reads the position from the ready
condition. The snapshot fixes the stage, and reversing that many known
permutations fixes the initial state. Thus all (N+1) × 4^N combinations
of preparation and stage are distinct points of the original 14^N states.

Rotate the stage cyclically on this subset and fix all other states.
This gives one time-independent permutation on the original rotors.
During the outward sweep its action agrees with evaluating the old wave
rule at the stage read from the current state (state_only). The final
step back to the initial condition is a chosen reversible closure (wraps).
It is not a prediction about the original wave past the first N updates.
The simple feedback formula alone is only certified on the outward sweep.

## Why the construction cannot be local on these variables

The theorem distant applies to every deterministic time-independent
update matching just the first two scheduled moves on every prepared
input, even without demanding invertibility. Let b be the result of one
move. Only site zero has left the prepared set. Restore that one site to
its original value to obtain another valid initial configuration a.

The entire remaining chain agrees between a and b. Yet a must next move
the even sites and b the odd sites. Every move changes phase. Every
output site beyond zero must therefore distinguish these inputs. On a
line the last site requires radius at least N−1. This already occurs
before the artificial closing step.

The nonlocality comes from requiring a globally alternating schedule
across all preparations, including every possible prepared tail. It does
not describe superluminal propagation. Local auxiliary states, restricted
preparations, or a different update protocol change the question.

The result removes an external stage argument from one finite sweep.
It retains discrete succession, a selected preparation class and a
global readout. It does not yet supply the full 2N-update timing needed
by [the boundary detector](SLIP_DIAL.md) or derive physical time.

Run atlas/check-slip-front.sh and python3 -B -m unittest atlas/test_slip_front.py.
