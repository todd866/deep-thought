# A common rotation can reveal a suppressed difference

Take a complete [balanced tree](BALANCED_TORUS.md) of depth d ≥ 2.
It carries k = 2ᵈ − 1 phases in k + 1 real coordinates. Apply the same
list of phase rotations to two configurations. Their intrinsic separation,
measured by the Euclidean distance between the lists of unit complex
numbers, stays constant.

**The largest possible ratio of encoded distances after and before
rotation is exactly k.** Lean proves the maximum squared ratio k².
The inverse rotation can suppress the same difference by the same factor.

## An example with 1,023 phases

Follow the leftmost path. Set all phases to +1 except the parent of the
deepest phase, which is −1. Compare opposite signs at the deepest phase.
The two inputs differ by 2. Their encodings differ by 1/512.

Turn the shared parent from −1 to +1 in both configurations. Leave the
differing phase untouched. The encoded distance becomes 1023/512.
A detector comparing these encodings at distance threshold 1 would
switch from indistinguishable to distinguishable. A second half-turn
restores the original pair.

## Why this is the maximum

Each split sends its incoming scalar a into the real and imaginary parts
of (1+a)z/2. An incoming difference therefore attenuates in both subtrees
while a new angular difference contributes in proportion to the local
radii. Keeping track of their largest possible values gives the sharper
two-sided bound for complete trees

    D / 2ᵈ ≤ E ≤ (1 − 1/2ᵈ) D

where D measures phase separation and E measures encoded separation.
Common rotations preserve D. The example attains both extremes on the
same pair of inputs.

The gain applies to the tree coordinates. A separate public readout that
sums them with compensating channels can remain constant. The result
describes sensitivity to a chosen change of phase. It does not establish
energy gain, spontaneous synchronisation or a physical registration law.

[Lean proof](PhaseGain.lean) · [Exact checks](test_rotating_tree.py)
for depths 2 through 10. Run `sh atlas/check-phase-gain.sh` and
`sh atlas/check-tests.sh -p test_rotating_tree.py`.
