# Twisted commands on the 145-state six-phase register

This extends [PHASE_COMMAND.md](PHASE_COMMAND.md) by adding the
zero-indexed signed coordinate permutation
`Q(x) = (x4, x3, -x5, -x1, -x0, x2)` after feedback and before noise.

Here `Q² = -I`, so `Q` has order 4. For `v = (1, 61, 34, 22, 17, 2)`,
`Q(v) ≡ 17v (mod 145)`, so `Q` multiplies orbit labels by 17 mod 145.
With the 145 translations, arbitrary words reduce to 580 affine
operations `i ↦ ai + b (mod 145)` with `a ∈ {1, 17, -1, -17}`.

Signed coordinate permutations are isometries of maximum wrapped
distance, preserving distortion 18 and per-step error radius 8.
Because `a - 1` is invertible modulo 145 for `a ≠ 1`, any word fixing
two distinct labels is the identity. These claims apply only to this
fixed command set.

For example, starting at zero, shifting by one then twisting gives 17.
Reversing the order gives 1. Each step applies feedback once, then up to
three twists and one translation, followed by a single disturbance.
Two twists followed by a translation by 2i reflect the register around
any chosen label i, swapping its 72 pairs of neighbours.

[Lean proof](Twist.lean) · [Verification script](check-twist.sh)
