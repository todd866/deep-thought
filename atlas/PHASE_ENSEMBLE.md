# A phase visible only to the full ensemble

Take n ≥ 1 independent uniform unit complex numbers g₁,…,gₙ. For a fixed phase z, add a closing channel c = z/(g₁⋯gₙ). A channel here is the relative phase of a [pair of coherent returns](RELATIVE_RETURN.md). It is invariant under a common phase change of that pair.

**One matched trial of all n+1 channels determines z.** Each channel can be read with the two calibrated intensities from the preceding construction. Multiply the decoded phases. The theorem `jointRead` verifies that the result is z. The phase is continuous, so exact recovery assumes ideal real readings.

**Every fixed proper subset has exactly the same distribution for every z.** This includes all functions of those channels. If the closing channel is missing, the rest do not depend on z. If channel i is missing, changing z to w and multiplying gᵢ by w/z preserves all observed channels pointwise. That rotation preserves the uniform distribution. The proof `missingLaw` uses translation invariance of the joint measure on the torus. The separate theorem `noDecoder` rules out exact recovery on all inputs even without a probability law.

For three channels the phase angles can be written as α, β, θ−α−β modulo a turn. Every pair looks like independent uniform phases. Their sum always gives θ. Repeating observations of a fixed pair on independent trials adds no information about θ. Combining different pairs from the same trial can reveal it.

## How a local phase becomes a collective one

Start with the phase z in one central channel and all other channels at 1. For each peripheral channel i, rotate it by gᵢ and rotate the centre by the inverse amount. Each exchange involves just two channels and can be undone with the inverse rotation. The theorem `distribute` proves that one pass produces the ensemble above. The order is immaterial provided each peripheral channel participates exactly once.

The theorem `orbit` gives the converse. Two configurations can be connected by such a pass exactly when their collective phases agree. For a given target, choose each peripheral rotation to be its target phase divided by its starting phase. Conservation forces the central channel to finish at its target too.

This identifies the level sets of the product map on the (n+1)-torus. Each is a copy of the n-torus, parametrised by the peripheral phases, with projection back to those coordinates as inverse. The explicit formulas give the geometry here. The Lean results establish the algebraic reachability claim.

The blindness result applies to the final phase channels with unobserved random rotations. An observer with the rotation settings or access to the initial central phase has extra information. Invertibility holds for each fixed choice of rotations.

## What survives disturbance

Multiplying each channel by an error phase multiplies the answer by the product of the errors. Thus even arbitrarily large errors that cancel in phase preserve the result exactly. An uncompensated rotation changes it by that rotation. The finite test also draws the closing channel from an independent trial, which makes the recovered phase uniform on the tested grid.

This extends [the parity example](PHASE_PARITY.md) to exact continuous phase recovery with an explicit intensity readout. The exchange law conserves an initial phase by construction. Whether a physical system spontaneously selects this law remains open. Separate channel statistics cannot by themselves establish that such a constraint exists.

[Lean proofs](PhaseEnsemble.lean) · [Finite controls](test_phase_ensemble.py)

Run `sh atlas/check-phase-ensemble.sh` and `python3 -B -m unittest atlas.test_phase_ensemble`.
