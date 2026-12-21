# Seven hidden bits can affect later intensity readings

The [eight-coordinate model](PHASE_SIGNS.md) permits 256 ways to flip
hidden signs without changing the entire visible response. At a common
checkpoint all eight magnitudes are at least 1/8. Can a fixed interaction
tell these possibilities apart without an external sign reference?

## Compare against one internal coordinate

Take the reference amplitude x from coordinate zero and y from one
of the other seven. Rotate their real plane by a quarter of a right
angle. The output amplitudes are (x+y)/√2 and (y−x)/√2. Their squared
amplitudes differ by

    Δ = 2xy.

The rotation is continuous, reversible and preserves total squared
amplitude. It converts relative sign into the identity of the stronger
output. Reversing both signs leaves the contrast unchanged.

## Exact count and noise margin

At the checkpoint, |Δ| ≥ 1/32 for all seven pairings. Every seven-bit
word occurs among the sign variants. An absolute error strictly below
1/32 in each contrast preserves every comparison. Two variants give
identical contrast vectors exactly when they agree or differ by a
global sign reversal. A record sufficient to predict those comparisons
therefore needs at least 128 values, even given the common visible
history. Seven bits suffice for the seven decisions at that checkpoint.

The seven pairings use the same input state. They are alternative probes
of that state. Reading them sequentially requires restoration or repeated
preparation. Only the mixing operation is proved reversible. The model
does not provide a non-disturbing detector, a procedure for locating
the checkpoint from visible history alone, or one dynamics that prepares
every variant. The relative orientations of the couplings are fixed.

Run `atlas/check-phase-contrast.sh` for [PhaseContrast.lean](PhaseContrast.lean).
