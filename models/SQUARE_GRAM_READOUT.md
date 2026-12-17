# What two noisy reference lines preserve

The [exact decoder](SQUARE_FULL_READOUT.md) divides by a pivot height that may approach zero. A different estimator gives a uniform bound for the doubled-angle Gram matrix. Assume one fixed configuration and an absolute error bound on every queried expectation, including the adaptive queries. No independence is required.

## A uniform linear error bound

Rotate doubled unit vectors so the first is $(1,0)$ and write the others as $(c_i,s_i)$. Let $G_{ij}=c_ic_j+s_is_j$. A score error of at most $ε>0$ implies dot error at most $η=\min(2,64\sqrt2 ε)$ after clipping to the physical score range and applying the [score identity](SQUARE_FULL_READOUT.md). Indeed the inferred absolute sine has error at most $16\sqrt2 ε$ and $G=1-2|\sin u|^2$.

1. Query row zero, obtaining $u_i$ with $|u_i-c_i|≤η$ after clipping to $[-1,1]$. Fix $u_0=1$. Pick $p≠0$ maximizing $B=1-u_p^2$. Set $D=B+2η$.
2. Query row $p$, reusing the shared edge and the known diagonal. Clip $\widehat G_{ip}-u_i u_p$ to $[-D,D]$ to obtain $x_i$.
3. Estimate each entry by clipping $u_i u_j+x_i x_j/D$ to $[-1,1]$. Use the exact diagonal.

**The maximum entry error is at most $12η$, including collinear configurations.** The [implementation](square_gram_readout.py) stores two vectors and computes entries on demand after $2n-3$ queries. The bound is entrywise. Enforcing the diagonal and clipping entries need not give a positive semidefinite matrix.

To prove the bound, $|u_i^2-c_i^2|≤2η$ implies $s_i^2≤D$ for every line by maximality. Thus $|s_i s_j|≤D$, including $a_i=s_i s_p$. Clipping cannot enlarge the residual error $|x_i-a_i|≤3η$. Write $P=s_p^2$, so $|P-D|≤4η$. Then
$$|x_i x_j-Ds_i s_j|≤|x_i x_j-a_i a_j|+|s_i s_j|\,|P-D|≤6ηD+4ηD.$$
Division by $D>0$ and the first-row product error $2η$ give the claim. Using only $|s_i|≤1$ would lose the cancellation at small pivots.

For two admissible preparations fitting the same adaptive transcript the true Gram matrices therefore differ by at most $24η$ entrywise. In the [complete-data stability proof](SQUARE_FULL_READOUT.md#stability-for-complete-data-below-threshold), replace the doubled-cosine error by $24η$. For $0<r<R$ this bounds their maximum centered phase difference by
$$36η\,(4r)/(\sin(R-r)\sin(4r)).$$
This bounds the diameter of the feasible set. It does not assert that either orientation returned by the exact decoder on noisy data is feasible.

## A sharp loss for predicting an unmeasured payoff

Converting an estimated entry back to a payoff has worst-case error at most $\sqrt{6η}/16$. The inner square root $\sqrt{(1-G)/2}$ incurs at most $\sqrt{6η}$ error and the outer function has slope at most $1/16$.

For this query policy no uniform linear payoff error bound holds over unrestricted line configurations. Take $t>0$ small and compare
$$ (0,2t,π/2+t,π/2+t),\qquad (0,2t,π/2+t,π/2-t). $$
Their first rows agree and choose the second line because $\sin(4t)>\sin(2t)$. Give the midpoint of the two possible answers on its second row. Both worlds fit this transcript within
$$ε=|f(π/2-t)-f(π/2-3t)|/2\sim (\sqrt2/16)t^2.$$
The missing pair differs by $f(2t)-f(0)\sim t/8$. Any prediction from that transcript errs by at least half that gap in one world. The square-root exponent is therefore sharp for this policy. This example is outside the small-radius uniqueness guarantee and does not bound other query policies.

[Lean](SquareGramReadout.lean) checks the height, clipping, product and completion inequalities. The adaptive argument, score conversion and asymptotic example are written proofs. [Tests](test_square_gram_readout.py) cover adversarial perturbations, rank one, near alignment and the shared noisy transcript.

A [different adaptive policy](SQUARE_ENDPOINT.md) adds within-group measurements and obtains linear payoff accuracy with a linear number of queries, including the two worlds above.
