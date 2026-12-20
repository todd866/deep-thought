# Opposite answers with identical direct scores

At the [per-entry cutoff](PRODUCT_CAP.md), the direct part of the
model must lose distinctions. For n independent questions in d < n
normal directions, there is **one pair of complementary words** whose
direct scores coincide on at least n−d+1 questions simultaneously.
Every one of those scores equals γ. The squared corrections switch
between zero and 2γ, supplying the entire reversal.

For example, in 501 directions and 1,000 questions, at least 500
questions tie on this pair. The other 500 may differ. The product
construction shows this count is sharp, since its 500 dedicated
questions reverse their direct scores on every complementary pair.

## One direct direction

For d = 1, every word containing both answers must have **exactly the
same direct context vector**. This includes 2ⁿ−2 words. The two uniform
words need not share it. The complete representation includes the mixed
terms and still distinguishes all words.

The conclusion has a quantitative version. With margin γ > 0 and a
cap B ≥ 2γ on each squared correction, any mixed word has direct scores
in the following intervals.

| Answer | Direct score |
|---|---|
| Yes | γ to (B−γ)²/γ |
| No | γ²/(B−γ) to B−γ |

For a yes and a no, compare that word with its opposite. In one dimension
the product of the two yes scores equals the product of the two no scores.
Both yes scores are at least γ. The all-yes word ensures a common
orientation, so both no scores are positive and at most B−γ. This yields
the intervals. At B = 2γ both shrink to γ. A nonzero scalar readout then
determines the direct vector uniquely.

## Why many questions tie together

Assume the cap equals 2γ and all words meet the signed margins.
A linear relation among question vectors has coefficients summing
to zero. To see this, request yes on positive coefficients and no
on negative ones. The direct scores on the two groups are respectively
at least and at most γ. The weighted score sum vanishes, so the sum of
coefficients is nonpositive. Reversing the relation gives the other
inequality. Equality forces every participating score to equal γ.

One relation can cover every question participating in any dependence.
Add relations one at a time, avoiding the finitely many multipliers
that would cancel a previously covered coordinate. The uncovered
questions together with one covered question are independent. Thus
at most d−1 questions remain uncovered. Apply the equality argument
to this relation and its negative, choosing opposite answers off the
support too.

These claims concern a quadratic graph with all binary words available.
The theorem does not assert equality of the full physical states.

[Lean proofs](CapRigidity.lean) · [Rational endpoint checks](test_cap_rigidity.py)

Run `sh atlas/check-cap-rigidity.sh` and `sh atlas/check-tests.sh -p test_cap_rigidity.py`.
