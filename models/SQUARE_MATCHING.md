# When extra dimensions remove the advantage of feedback

Keep the [fresh win/loss experiment](SQUARE_SHOTS.md) with simultaneous payoff error $δ≤π/384$ and success probability at least $2/3$. Compare the same pair response on lines in a plane and on lines in $ℝ^n$. In the plane three batches cost order $n\log n/δ^2$. **In dimension $n$ the worst-case expected cost is $Θ(n^2\log n/δ^2)$ even with unrestricted adaptive feedback.** The lower bound still holds inside a known cone of half-angle $\arcsin(64δ)$ about a common axis.

## The controlled change of model

For unit centers $u,v$ define
$$P(u,v)=1/2+(\sqrt2+\sqrt{1+\sqrt{1-(u·v)^2}})/8.$$
This is exactly the previous payoff on a plane. It also arises from a vector version of the [private cue game](SQUARE_RING.md). Here correlations are Euclidean inner products of real unit vectors. Each cue has its fixed center and may choose an independent leaf direction for each other label. This drops the qubit dimension bound and the single plane per cue in the earlier rules. Within this vector model the comparison varies only dimension. No physical implementation or empirical consequence is assumed.

Indeed, let $s,t$ be the two Alice vectors for an edge, and $w,z$ the leaves answering the first and second questions under the opposite cues. Averaging the fair sign, cue and question gives
$$16(P_{\rm strategy}-1/2)=s·(u+v)+t·(u-v)+(s+t)·w+(s-t)·z.$$
The right side is bounded by $‖u+v‖+‖u-v‖+2\sqrt2$ by Cauchy–Schwarz and the parallelogram identity. Normalize $u+v,u-v$ as $s,t$, using an orthogonal completion if one vanishes. They are orthogonal, so taking $w,z$ along $s+t,s-t$ attains the bound. Squaring the sum of the first two norms gives $4+4\sqrt{1-(u·v)^2}$. Every edge can attain this simultaneously because its leaves are private to that edge.

## Hiding a matching near a lock

For any matching $M$ of disjoint unordered pairs, we need one configuration in which each marked pair has score $p_1$ and every other pair has score $p_0$, with $3δ≤p_0-p_1≤6δ$. The two levels are common to all matchings.

Let $h$ be the normalized all-ones vector, $ρ=64δ$, and set
$$v_i=(\sqrt{1-ρ^2+ρ^2/n}-ρ/\sqrt n)h+ρe_i.$$
These are unit vectors, each with projection onto $h$ at least $\sqrt{1-ρ^2}$. Any two distinct ones have dot product $1-ρ^2$. For each marked pair replace its second vector by a copy of its first. No other pair becomes coincident. Thus adding a disjoint pair changes exactly one score. With $s=ρ\sqrt{2-ρ^2}$ the score difference is $s/(8(1+\sqrt{1+s}))$. Since $ρ<0.6$, this lies between $3δ$ and $6δ$. Labels may coincide in this construction.

The [implementation](square_matching.py) also provides a full-rank version without repeated lines. Use disjoint two-coordinate blocks with sine of the marked angle $(\sqrt2-24δ)^2-1$ and orthogonal unmarked pairs. The score difference is exactly $3δ$. The cone guarantee is specific to the first construction.

## Charging all possible additions

Put $s=⌊n/4⌋$. Each size-$s$ matching $M$ has $D=\binom{n-2s}{2}$ extensions $N$ by one edge. Each size-$(s+1)$ matching has $k=s+1$ deletions. Thresholding the reported scores between levels recovers the exact matching on the simultaneous success event.

Let $P_M$ denote the full transcript law, including observer coins. For each incidence $M⊂N$ let $p_{NM}$ be the probability under $N$ of decoding $M$. Under $M$ that event has probability at least $2/3$. For fixed $N$ the wrong deletion events are disjoint and sum to at most $1/3$, so at least half satisfy $p_{NM}≤1/k$. For those incidences the binary relative entropy bound gives
$$D_{\rm KL}(P_M\Vert P_N)≥(2/3)\log k-\log 2.$$

In the opposite counting direction, under fixed $M$ each extension adds a different edge $e$. Condition on the same tape and history. The next decision rule is identical under both hypotheses, and only a trial on $e$ contributes relative entropy. By the [Bernoulli likelihood argument](SQUARE_SHOTS.md#why-full-simultaneous-accuracy-costs-a-logarithm-even-with-feedback), the divergence is at most $81(6δ)^2\mathbb E_M T_e$, where $T_e$ counts trials on that pair. This direction of comparison matters. Each row charges a single baseline's budget across all possible additions.

Sum over incidences and use that their count equals both the number of rows times $D$ and the number of columns times $k$. Worst-case expected cost is at least
$$\frac{D((2/3)\log k-\log 2)}{2·81·(6δ)^2}.$$
This yields the asserted order for large $n$. A single binary comparison supplies the constant-order-in-$n$ lower bound for bounded sizes. Direct independent averaging with a union bound gives the matching upper bound in one batch.

## Scope and checks

The dimension may grow with the number of labels. This does not locate a transition at any fixed dimension such as three. Feedback can fail to save trials even when all centers are nearly aligned because near alignment alone does not force different pair scores to share informative variation. For exact scores the all-unmarked transcript already forces a deterministic observer to inspect every edge, since any omitted pair could be marked.

The [tests](test_square_matching.py) evaluate the strategy directly, compare it with planar scores, enumerate all 8-label extensions from two to three pairs, and check the cone construction across several sizes and tolerances. The sample-complexity proof is written mathematics.

[Lean](SquareMatching.lean) verifies the rectangular summation argument, separated estimates and the rare-deletion logarithmic inequality. The [isolated-pair criterion](SQUARE_CONE.md) determines which edges can change alone near alignment for exact scores.
