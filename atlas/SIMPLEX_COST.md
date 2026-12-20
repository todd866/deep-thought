# A continuous cost with a jump in optimal dimension

Imagine the answers 011, 101 and 110. Allow their context vectors to move
apart by a tiny amount. At the least possible interaction cost, they form
an equilateral triangle. A plane can hold that triangle. Yet the linear
readout in this model needs three normal directions to achieve the optimum
and also handle 111. At zero allowed separation a single direction suffices.

## General statement

Keep the [pair model](PAIR_DISTANCE.md) with a nonexpanding linear readout
and positive curvature margin γ. The model must give the required signs
on all binary words. Charge only the n words with a single no, for n ≥ 2.
Each charged word contributes the sum of squared mixed derivatives over its
questions. Require pairwise distances among their context vectors to be
at most √2 δ, where 0 ≤ δ ≤ 2γ.

| Allowed separation | Minimum total mixed cost | Least normal dimension attaining it |
| --- | --- | --- |
| Zero | 2γn | 1 |
| √2 δ with δ positive | n(2γ − δ) | n |

At zero, use the same context scalar γ(n+1) for every word, with all
question scalars 1/(n+1). Subtract 2γ via a squared mixed derivative for
each no. Dimension zero cannot produce a positive score. For positive δ,
use unit question axes. Set the score on each yes to γ and on each no
to γ−δ. Subtract 2γ−δ at each no. Both witnesses also accommodate the
all-yes word inside the diameter bound at zero additional mixed cost.

## Why the geometry is forced

Each pair differs on two questions. Summing the sharp pair inequalities
counts every word n−1 times. At equality every pair must be optimal.
Pair rigidity then forces the score difference from word j to word i to
be δ(eⱼ−eᵢ). Since the readout cannot increase distances, every context
distance saturates the bound. For positive δ these are the vertices of a
regular simplex.

The differences span the zero-sum hyperplane. A linear readout serving
the all-yes word also produces a vector whose coordinates are all positive.
That vector lies outside the hyperplane, forcing rank n. The proof uses
the equivalent kernel argument. An unrestricted additive bias would
change this reasoning.

## What a near optimum can hide

For n = 1000, γ = 1 and δ = 0.000001, exact optimality takes 1000 normal
directions and costs 1999.999. The one-direction construction remains
feasible and costs 2000. Thus a small absolute error tolerance on cost can
conceal a large difference in dimension. This discontinuity concerns the
dimension needed for exact optimisation. It does not imply a phase
transition in physical matter or measure thermodynamic energy.

[Lean proofs](SimplexCost.lean) · Run `sh atlas/check-simplex-cost.sh`.
