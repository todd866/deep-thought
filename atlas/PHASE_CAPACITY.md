# How many channels hide a full phase?

A linear readout of r real channel activations reports n real numbers.
It must approximate every binary word with absolute error strictly below
1/2 in each entry. Ask for a continuous circle of distinct positive
activation states with exactly the same numerical record.

**The minimum r is n + 2.** For 500 readings, 501 channels can already
hide an [interval](SILENT_ARC.md). But 502 are necessary and sufficient
for a full circle of distinct phases. A single hidden coordinate can
oscillate back and forth if something else remembers the direction.

## Why two more directions are necessary

The n readout rows are linearly independent. Any proposed nonzero
dependence is contradicted by requesting the sign pattern of its
coefficients and then its complement. Their weighted outputs differ
strictly even after approximation.

Choose a channel distinguishing a phase from its opposite. As the phase
rotates halfway around the circle, the difference in this channel between
opposite phases changes sign. It vanishes somewhere by continuity.
A second channel must distinguish that pair. The two differences between
states are invisible to the readout and linearly independent. This lower
bound even allows signed weights.

## A reversible example

Take a unit complex number z with coordinates x and y. The two extra
activations are X = (2+x)/12 and Y = (2+y)/12. Each ordinary activation
is 1 − X − cᵢY, where c₀ = 1 and all other cᵢ = 2. Each reading adds
X + cᵢY back to its ordinary activation. All activations stay positive
and every reading stays exactly one. The same readout reproduces every
binary word by putting it in the ordinary channels with X = Y = 0.

Multiplying z by a fixed unit complex number advances the state.
Multiplying by its inverse restores it. Any single continuous real-valued
probe must confuse some opposite phases. Measuring X and Y together
recovers the phase exactly.

The circle is an orbit inside a larger set of compatible states. The
rotation is specified as a model rule. No physical oscillator, rate,
energy cost or emergence of time is inferred from the readout alone.

[Lean proofs](PhaseCapacity.lean) · [Exact rational checks](test_phase_capacity.py)
for 34 circle points at each n from 3 to 8. Run
`sh atlas/check-phase-capacity.sh` and
`sh atlas/check-tests.sh -p test_phase_capacity.py`.
