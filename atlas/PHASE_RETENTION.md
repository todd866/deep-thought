# Infinite information and persistent memory

A reversible driver can carry an arbitrary two-sided binary sequence
behind one visible motion. Can its current state also carry a stable,
permanent label that distinguishes different histories?

On the [hidden shift](PHASE_PROBE.md), every continuous readout into a
metric space that is unchanged after each three-step update is constant.
This includes a binary label that tolerates small changes in the state.
The readout may inspect both internal coordinates.

## Why the obstruction holds

Choose a positive integer k. Give each integer n a target state in the
hidden set. Copy the target's 2k central bits into the block centred at
2kn in one new word. These blocks are disjoint. The resulting single
orbit comes within

    r(k) = 1 / (8 · 63^k)

of each target at driver step 6kn. The [diameter estimate](PHASE_FRACTAL.md)
supplies the error bound. This is an existence theorem for an initial
condition, with no control inputs during the motion.

A readout constant on pairs within r(k) therefore reproduces any
prescribed sequence of its attainable values at this cadence. Even
when the entire visible motion repeats, such a readout can change
repeatedly. A particular orbit can also keep the same value forever.

## Approximate retention

Suppose a distance of at most r(k) changes a readout by less than ε,
and every three-step update changes it by at most δ. For any two encoded
states the distance between their readings is strictly less than

    2ε + 2kδ.

The first term pays for visiting the two targets to finite precision.
The second pays for drift between visits. With zero drift, compactness
and continuity allow arbitrarily small ε, forcing equal readings.

This rules out a nonconstant, continuous, conserved label on the whole
encoded set. It leaves room for an external register, a restricted set
of histories, a time-dependent decoder or a discontinuous invariant.
The argument does not establish a thermodynamic cost of storage.

[Lean proofs](PhaseRetention.lean) include `visits`, `arbitrary`,
`tradeoff` and `invariant`. Run `sh atlas/check-phase-retention.sh`.
