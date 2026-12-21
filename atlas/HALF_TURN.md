# A closed loop can switch a memory

Take a complex state z initially at √3. On a zero bit leave it still and
on a one bit turn it through π. With no disturbance, throughout every
step the radius is exactly √3. At the end the sign of the real part
distinguishes even from odd parity. A continuous record of magnitude
alone carries no information about the word. An observer with a phase
reference can see the turns.

## Why the loop matters

Under the map z ↦ z² the two poles have the same image. A half-turn
projects to a full circle, starting and ending at 3. Any continuous
square root of this particular projected path that starts at √3 must
finish at −√3. At each instant the possible roots are antipodal and
never meet. Switching between them would require equal distance to
both at some instant, impossible for either root. This is the familiar
monodromy of the square root. The projected trajectory contains the
winding information even though its endpoints agree.

On a real line two continuous trajectories exchanging their order must
meet. The planar turn permits a continuous exchange without that meeting.
The circle itself has one intrinsic dimension. This obstruction concerns
the topology of a line and the requirement of continuous collision-free
interpolation. A discrete scalar sign flip computes parity too.

## Restoring feedback and errors

For an input b in {0,1}, a real error e fixed during this step, an
initial state x+iy and fractional progress 0 ≤ t ≤ 1, use

    z(t) = exp(iπbt) [(1−t)x + t(f(x)+e) + iy]
    f(x) = x + (3x−x³)/24.

For fixed b, e and t this map is injective on the strip |x| ≤ 3.
The interpolated real gain is strictly increasing and rotation is
invertible. With |e| ≤ 1/12 on every step, the signed real coordinate
at each step boundary has magnitude between 1 and 3 and records the
running parity. The constant radius and exact projected loop claims
use zero error. The error bound permits real gain errors only, with
exact turns. Injectivity does not imply conservation of energy.

## The sampling comparison

For uniform words conditioned on parity, fewer than n adaptive bit
queries have the same transcript law in both classes, by the untouched
coordinate argument in [RunLength](RUN_LENGTH.md). This device processes
all n bits once. For ten inputs it uses ten controlled steps, compared
with 5,632 pulses in the earlier exhaustive comparison schedule. The
operations differ. The earlier schedule also implements arbitrary
acceptance sets. There is no general scalar runtime lower bound here.

[Lean source](HalfTurn.lean) includes the continuous path, collision
test, one-pass decoding, constant-radius proof and forced endpoint.
Run `sh atlas/check-half-turn.sh` from the repository root.
