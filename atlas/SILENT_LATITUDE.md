# One extra dimension changes what can be predicted

Suppose an observer knows all N + 1 state vectors v₀,…,v_N, with N ≥ 1. Their pairwise inner products are a raised to the separation in steps, where |a| < 1. This is the history produced by one orthogonal update with geometric decay in overlap with the initial unit vector.

Keep the entire history fixed and require every candidate update to preserve orientation. What can the next overlap be?

| Ambient dimension | Possible next overlap |
| --- | --- |
| At most N | No such history exists |
| N + 1 | One value |
| N + 2 or more | Every value in [a^(N+1) − (1 − a²), a^(N+1) + (1 − a²)] |

The first two rows use [the dimension bound](SILENT_DILATION.md), [orientation rigidity](SILENT_ORIENTATION.md) and the opposite-orientation construction. The last row holds for every compatible vector history in a real finite-dimensional inner product space. The update is unknown but fixed within each candidate model.

## Where the interval comes from

Subtract a times the preceding state from the next state. This forward residual and the backward residual v₀ − a v₁ are both orthogonal to v₁,…,v_N. Both have squared length 1 − a². Their inner product is the difference between the next overlap and the extrapolation a^(N+1).

At minimum dimension the two residuals share a line. One additional dimension gives them a plane. Their relative angle can now vary continuously. The construction aligns a reference orbit to the prescribed history, reflects its next residual onto the chosen direction, and, if needed, corrects orientation with a second reflection that leaves the reference segment intact.

For a = 1/20 and N = 100 the interval is centred at 20⁻¹⁰¹ and has radius 0.9975. Even the extrapolated reading itself becomes possible in dimension 102. No increase in precision on those 101 historical states distinguishes the candidate maps.

This is a change in the set of mathematical explanations compatible with exact observations. It does not establish a physical phase transition, a curvature change or unpredictability when the update is known. Realising the observed segment by distinct maps is different from a single deterministic map branching from a fixed state.

[Lean source](SilentLatitude.lean) proves the bound, orientation-preserving construction, arbitrary-history extension and exact interval equivalence. Run `atlas/check-silent-latitude.sh` to check the four theorems and audit their axioms.
