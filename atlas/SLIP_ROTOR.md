# A reversible switch with one hidden direction bit

A complete displacement snapshot can fail to predict even the next
absolute error. On this orbit a single exact scalar and a direction bit
recover the entire phase. The observer can then calculate every future
and past displacement. This is an observability result for a constructed
one-dimensional cycle in a high-dimensional space.

## Rule

For 2n sites, n ≥ 2, advance one phase p by one modulo 4n+2. Its
height t is the smaller of p and 4n+2−p. At heights 0 and 2n+1 use
the two staggered endpoint plans. The remaining heights index the
contracted midpoints from [the two-source switch](SLIP_DRIVE.md).

After r flips, the even prefix has length k = min(n, floor(r/2)+1)
for r positive and k = 0 initially. The odd prefix has length r−k.
At height t between 1 and 2n use the midpoint between the plans after
t−1 and t flips, contracted toward −1/6 by a fraction 1/(2n).

[SlipRotor.lean](SlipRotor.lean) proves the phase visits every position,
reaches the opposite plan after 2n+1 ticks and returns after 4n+2 ticks.
For 0 ≤ a < 3b every straight segment between successive outputs stays
within baseline drag and the previous squared-error cap. At most two
nonnegative sources suffice in the dense equilibrium readout throughout.

## What a snapshot loses

At phases 1 and 4n+1, the entire displacement vectors coincide. One
successor is at the second handoff with a half-turn error. The other is
at the starting plan with zero error. This rules out any exact memoryless
predictor from displacements alone, including a nonlinear predictor.

Let C be the sum of even displacements minus the sum of odd displacements.
Its endpoint values are −n and n. At interior heights it equals

    C = (1 − 1/(2n)) (t − n − 1/2).

This strictly increases with height. At tick boundaries C together with
the bit p ≤ 2n+1 determines phase uniquely. The bit is extra information
relative to a measured scalar. The scalar itself carries information
that grows with ring size.

## Limits

The uniform phase update is reversible and needs no sequence of external
commands after initialisation. The observation rule encodes the handoff
order explicitly. The model supplies a phase and a tick, and does not
derive either from local oscillator interactions. The hidden direction
is analogous to the sign of velocity. The theorem does not demonstrate
dissipative hysteresis, emergent time or fundamental randomness.

Run atlas/check-slip-rotor.sh and python3 -B -m unittest atlas/test_slip_rotor.py.
