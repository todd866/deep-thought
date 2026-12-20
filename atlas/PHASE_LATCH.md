# Latching a collective bit from arbitrary hidden histories

The [previous model](PHASE_SYNDROME.md) required the same parity in
every column of the starting population. Here every binary history is
allowed. We change the update law. At the first sample the population's
parity selects a bit, which the law keeps readable thereafter.

## A reversible interaction

Rows are drivers, columns are integer sample indices. Choose one row j
as the actuator. Before each ordinary shift, compare the parity of column
0 with the parity of column 1. If they differ, flip both entries in row j
at those columns. Then shift every row one place to the left.

This exchanges the two column parities before the shift. Column 0 keeps
its old parity. The incoming parity moves to column −1. All other column
parities advance normally. The inverse shifts right and repeats the same
exchange. No blank tape or extra memory cell is required in this symbolic
model. The update uses a collective parity comparison at each step.

## What one observer can learn

Flipping any entire row changes the stored bit and commutes with the
update, even when that row is the actuator. Consequently, for every
initial condition and every omitted row there is another initial
condition with the opposite bit and identical internal histories on
all observed rows at every forward step. This is a deterministic
ambiguity statement. Statistical inference would require a prior.

With every row available, thresholding the second coordinates at 0.35
and taking parity reads the stored bit. Errors strictly smaller than
0.04 per coordinate are tolerated. The same margin suffices for both
parities used by the controller, given the present and one ordinary
three-step lookahead sample.

## Scope

The law stores a correlation present at the start. It does not force
the entire two-sided history into a constant-parity sector or correct
an arbitrary later change to the stored parity. The bit exchange is
specified on binary histories. Its implementation as a physical
interaction, energetic cost and spontaneous emergence remain open.

[Lean proofs](PhaseLatch.lean) · Run `sh atlas/check-phase-latch.sh`.
`python3 -B -m unittest atlas.test_phase_latch` independently exhausts
all 4,096 three-row four-column rings and all three actuator choices.
