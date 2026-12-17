# How much of the pair must leak?

In the [triple CHSH protocol](SQUARE_DRIFT.md), a referee draws a uniform edge $E$ of a triangle, a fair sign and a uniform endpoint $J$ of the edge. Alice receives edge and sign, Bob receives endpoint. Add a finite classical cue $Y$ drawn from the edge alone. It carries no additional information about the sign or endpoint given the edge. The state is prepared independently of the draw and cue randomness. Bob still measures a projective qubit observable. Condition throughout on any prearranged classical coins and past history, allowing the players to time-share strategies. Include that information in all guessing and information budgets.

Write $P=(5+\sqrt3)/8$ for the planar ceiling and $Q=(2+\sqrt2)/4$ for the ideal ceiling. Price the cue by Bob's optimal probability of guessing the edge, either $g$ before receiving his endpoint or $h$ afterwards. Use one budget at a time. The maximum win probability is $P+(Q-P)t$ with the following **exact** fractions, capped at one.

| Who knows the cue and which plane is allowed | Using g | Using h |
|---|---:|---:|
| Both know it, one plane | $6(g-1/3)$ | $4(h-1/2)$ |
| Bob alone, one plane across cues | $3(g-1/3)$ | $3(h-1/2)$ |

Planes may change between rounds. Both cases require all counterfactual settings of Bob within a given round to lie in one common plane. These are conditional model bounds. No cue is assumed present in any hardware experiment.

## Attaining the endpoints

For a public cue, announce a uniformly chosen edge other than the true one. Either remaining edge contains their common vertex. In a fixed plane put that vertex on X and the other two on Z. If Alice sees the cue she knows which normalized signed sum to measure on a Bell pair. This gives $g=1/2,h=3/4$. At the common vertex two edges are equally likely. At a leaf only one is possible.

For a private cue call the edges 01, 02, 12. Send A on 02, B on 12, and a fair choice on 01. Bob's frames in vertex order are (X,Z,Z) and (X,Z,X). Each edge has a fixed ordered pair of orthogonal axes wherever it occurs. Alice therefore needs only her edge and sign to choose the transposed normalized signed sum. This gives $g=2/3,h=5/6$. In both cases the win rate is $Q$. Mixing with the no-cue planar trine gives each line in the table. If more information is allowed Bob can ignore it.

## Break any cue channel into three types

For each cue sort its three likelihoods conditional on the edges as $x≤y≤z$. Split the likelihood vector into a constant part $x$, an increment $y-x$ on the two most likely edges, and an increment $z-y$ on the most likely one. The players keep their original measurements in this bookkeeping split. The three parts have uniform posterior on three, two and one edges respectively. Summing their masses over cues gives $a,b,c$ with sum one. The order is preserved, so the same best guesses work on every part, including after restricting to edges incident to any given endpoint. Thus

$$
g=a/3+b/2+c,\qquad h=a/2+3b/4+c.
$$

The uniform part scores at most $P$ and everything else at most $Q$ by the two-setting bound. The fraction lost relative to $Q$ in units $Q-P$ is at least $a$, which dominates both $3-6g$ and $3-4h$. This proves the public upper bounds.

## Why hiding the cue changes the answer

Divide $b$ into three masses $b_i$ by the common vertex of each two-edge support. Extract equal mass from each, totaling $t=3\min_i b_i$. On this balanced subexperiment each true edge occurs equally often with either endpoint as common vertex. Half the trials ask Bob for that common vertex. Conditional on this half, the requested index is uniform within each edge. At index $i$ the distribution of cues in the extracted part depends only on $i$, since both incident edges have equal likelihood there. Alice has no cue. Bob can equivalently pre-sample one setting per index independently from these distributions. The resulting frame is planar by the common-plane assumption, so this half scores at most $P$.

In the other half Bob is asked for the leaf. Again the endpoint is uniform on each edge. For each edge his two possible settings may now depend on that edge, but remain independent of the sign. The two-setting bound gives at most $Q$. Thus the total loss fraction is at least $a+t/2$.

The two largest masses share one edge. That edge receives half their sum, plus $a/3$ from the uniform part, out of a total of $1/3$. Hence $t≥b-2c$. The loss is at least $a+(b-2c)/2=2-3g$ and also at least $a+(b-2c)/4=5/2-3h$, using $t≥0$ when needed. This proves the private bounds.

## Minimum mutual information for reaching Q

A public cue must leave support at most two, hence costs at least $\log_2(3/2)$ bits about the edge. Uniform exclusion attains it. For a private cue equality at $Q$ requires $a=t=0$. Some pair of edges never co-occurs in any posterior support. Call them the two outer edges. Given the cue, learning whether the edge is outer identifies it. Conditional entropy is therefore at most the binary entropy of 2/3, giving a minimum cost of **2/3 bit**. The private construction attains it. These costs are conditional mutual information before the endpoint is given, not message lengths.

[Tests](test_square_cue.py) check the mass bounds over 3,375 channels, the two endpoint information costs and the private frame assignments. The [calculator](square_cue.py) applies to the stated access rules. The private proof does not cover cue-dependent rotations of the whole plane.

## At the ideal score the private information cost survives plane rotation

Allow a different plane for each cue but still require all three Bob settings for that cue to lie in it. Keep the prepared state independent of the cue. At $Q$ every occupied edge and cue must attain both norm bounds, so its two Bob directions are orthogonal. Purify the state to $ψ$. Equality in Cauchy–Schwarz gives
$$
(A_{e,±}\otimes I)ψ=(I\otimes (B_{i,y}±B_{j,y})/\sqrt2)ψ
$$
for the two signs on edge $e=ij$, with identity on the purifying system understood. The left side is cue independent. Adding and subtracting shows both endpoint actions on $ψ$ are cue independent on that edge. Distinct Pauli directions cannot agree on $ψ$ since the square of their difference is the squared Euclidean distance times identity.

If all three two-edge supports occur, for every vertex its two incident edges must use the same direction there, since some cue permits both. This forces three globally consistent, mutually orthogonal directions. Each two-edge cue covers all three vertices and would require all three directions in its plane, a contradiction. Thus the same missing-support argument applies at $Q$ and the private endpoint costs remain exact. The [triangle argument](SQUARE_TURN.md) now covers intermediate scores for the post-index budget h even under these rotations. The [sharp edge estimate](SQUARE_SWAP.md) establishes the pre-index curve under rotations and quantifies plane alignment.
