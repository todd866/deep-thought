# When an interaction must have its own channel

Take 1,000 independent questions in 501 normal directions at the
[interaction cutoff](PRODUCT_CAP.md). Write the squared correction as

    Cᵢₓ = Σₖ aᵢₖ bₓₖ,     aᵢₖ ≥ 0, bₓₖ ≥ 0.

Call each term a channel. The factors are nonnegative, as they are when
a mixed coefficient is a product and the correction squares it. The
channel count here is independent of the number of normal directions.

**With the minimum 500 channels, a set of 499 questions must each read
a single distinct channel.** The remaining channel has zero weight on
all 499. It contributes to at least one other question. Other questions
can also use the 499 channels.

On a family of 2⁴⁹⁹ inputs the 499 direct scores all stay at γ and each
selected channel takes two levels. They are zero on yes and 2γ divided
by its question weight on no. Every combination occurs. On inputs
outside the family, other channel levels are possible.

## Why this wiring is forced

For 1 ≤ d < n select n−d questions using the [independent assignment
theorem](INDEPENDENT_CUBE.md). Request any one no and all other selected
answers yes. Only the no needs a positive correction in this set. At
least one term must contribute to it. Nonnegativity prevents cancellation,
so the same channel has zero weight on every other selected question.
Different choices of the no require distinct channels.

Next prescribe positive coefficients on all selected questions in a
linear relation among the question vectors. The coefficients sum to zero
at the cutoff. Some outside coefficient must therefore be negative.
The corresponding input makes every selected correction zero and that
outside correction positive. This forces one additional channel.

With exactly n−d+1 channels these witnesses exhaust the available terms.
Each selected question therefore has just one nonzero weight on every
input. A construction at this count exists for every 1 ≤ d < n.

The theorem constrains a nonnegative factorisation. Signed factors can
cancel. A physical interpretation would also require evidence identifying
these mathematical channels with observable components.

[Lean proofs](PrivateFeatures.lean) · [Binary mask checks](test_private_features.py)

Run `sh atlas/check-private-features.sh`, `sh atlas/check-correction-features.sh`
and `sh atlas/check-tests.sh -p test_private_features.py`.
