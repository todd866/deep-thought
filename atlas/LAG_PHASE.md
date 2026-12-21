# Identical linear response, opposite next observations

For any positive L, take L real phase coordinates. Encode each bit by
phase 0 or π and read the sign of the first cosine. Every reversible
law in the [minimal binary window classification](LAG_WINDOW.md) has a
smooth invertible realisation on this same space with this same readout.

Shift the phase coordinates left. Move the first to the end and add
a smooth angle determined by the remaining coordinates. To undo the
step, the remaining coordinates are still available, so subtract
the angle and rotate the order back.

## How the law enters

For each suffix u, multiply one factor per suffix coordinate. Use
(1 + cos x)/2 for a zero and (1 − cos x)/2 for a one. At encoded
points this product is one exactly for the matching suffix and zero
otherwise. Sum the products selected by the Boolean rule g and multiply
by π. This gives the required half-turn when g is true.

At every encoded state the added angle has zero directional derivative
in every direction. Consequently the one-step linearisation is just
the cyclic coordinate permutation, independently of g. The value of
the added angle can still differ by π. Measuring the full update or its
higher-order response can therefore distinguish laws that the linear
response alone cannot.

For L = 8 the earlier classification gives 2^128 distinct next-bit
laws. All reproduce the initial eight bits from the same encoded input.
Complementary laws disagree on the ninth for every such input. No
random sampling assumption is needed for this pointwise statement.

## Scope

The proof uses a discrete-time diffeomorphism on real phase coordinates.
It establishes exact simulation on the encoded set. It does not derive
an autonomous continuous-time flow, robustness to finite perturbations,
or an efficient physical implementation. The sum can use exponentially
many terms. A shared first derivative does not give equality of the maps
on a neighbourhood.

[Thirteen Lean theorems](LagPhase.lean) · Run `atlas/check-lag-phase.sh`.
See `smoothTurn`, `smoothUndo`, `orbit`, `flat` and `divergence`.
