# When hiding a bit forces fragility

Suppose a fair binary outcome is read exactly by a fixed deterministic decoder of n ≥ 1 binary cells. Allow arbitrary probabilities on the full strings. If losing any one cell makes the two outcome distributions identical, the only decoders are parity and its complement. Every string has equal probability. Changing one cell always changes the answer.

This is a converse to [collective records](COLLECTIVE_RECORD.md). It does not assume independent cells, uniform preparation, or a particular write operation.

## How much can one cell protect?

Fix a cell. Let S be the probability the decoder still gives the original answer after that cell is flipped, using the original distribution of strings. Let D be total variation distance between the distributions of the remaining cells conditional on the two outcomes. Then

    S ≤ D.

For example, 90% survival forces the remaining cells to support at least 95% optimal prediction accuracy with equal priors. At each remaining pattern, pick the more likely label. Summing those larger probabilities gives (1+D)/2. This concerns the best possible predictor with knowledge of the distribution.

To see the bound, group strings by the remaining pattern y. Its two completions have masses u and v. Give each mass a sign according to its decoded outcome. The absolute signed sum is that pattern's contribution to D. When the two labels agree, both flips preserve the answer and the contribution is u+v. When they differ, neither flip preserves it and the contribution is |u−v|. Summing proves the inequality.

If D vanishes for every cell, each edge must balance. Adjacent strings have equal mass and opposite labels wherever the mass is positive. The cube is connected, so a single positive mass propagates everywhere. Each step reverses the sign, giving parity up to the choice of the initial label.

## The bound is sharp at every level

Take three cells X, F and R. Choose X and R independently and uniformly. Independently set the flag F with probability t. If F is set, read R. Otherwise read the parity of X and R.

Flipping X preserves the answer exactly when F is set. Without X, the other two cells give the answer on that same fraction of trials and leave it entirely unknown otherwise. Both S and D are t for every real t between zero and one. This construction concerns the chosen cell X. It does not assert simultaneous equality at a prescribed level for all three cells.

## Scope and verification

[Lean](BlindRigidity.lean) proves the finite-sum bound (tvBound), the three-cell construction including normalisation (sharp), the edge equivalence (blindIff), constant mass and forced flips (forcedFlip), and the signed parity formula (rigid). Probability normalisation and fair priors give the interpretation of the finite sums. The prediction example above is a paper consequence.

A tissue with a stable response under perturbation could have redundancy, nonbinary states, recovery dynamics, or a different readout. A physical intervention need not implement a single binary flip. The theorem gives a way to reject a specific static model.

Run sh atlas/check-blind-rigidity.sh and python3 -B -m unittest atlas.test_blind_rigidity.
