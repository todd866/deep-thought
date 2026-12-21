# One simultaneous readout with one missing comparison

The [reference comparisons](PHASE_CONTRAST.md) reuse one coordinate in
seven different probes. A ring lets all comparisons run together.
Start with eight real amplitudes xᵢ and eight zero auxiliary amplitudes.

1. Rotate each input pair by −π/4, splitting its squared amplitude equally.
2. Route the second outputs around the ring by one position.
3. Rotate each new pair by π/4.

The two outputs at position i are (xᵢ + xᵢ₊₁)/2 and (xᵢ₊₁ − xᵢ)/2.
The contrast, defined as **first intensity minus second
intensity** is xᵢ xᵢ₊₁. All 16 output amplitudes coexist. The two rotation
layers and the wiring permutation together are invertible and conserve
the sum of squares for arbitrary inputs.

At the [common checkpoint](PHASE_SIGNS.md) every magnitude is at least
1/8, so each contrast has magnitude at least 1/64. The signs tell us
whether neighbours agree. Delete any one known comparison and the
remaining path still connects all eight coordinates. Start at one end
with a chosen sign and propagate it along the path. This recovers all
relative signs, leaving the global reversal free.

The theorem `oneLoss` proves uniqueness up to that reversal when each
retained contrast has absolute error strictly below 1/64. The missing
position must be known. An undetected wrong sign is a different problem.

For a separate benchmark with every input magnitude exactly 1/8,
the ring achieves equal absolute contrast 1/64 in every pair. No
allocation of the same total squared amplitude across eight output
pairs can raise the weakest contrast above that. The benchmark does
not assert that a particular rotation family reaches that equal input.

The model assumes access to the eight coordinates at the checkpoint.
The readout network is reversible before detection. Detection, timing
and physical implementation are outside the theorem.

Run `atlas/check-phase-ring-read.sh` for [PhaseRingRead.lean](PhaseRingRead.lean).
