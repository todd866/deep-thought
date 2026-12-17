# One player can unlock a correlation while the other keeps the same plan

Give Alice and Bob three pairs. On pair j the state conditional on a sign sⱼ is

$$|ψ_s⟩=(|00⟩+i s|11⟩)/√2.$$

The middle sign is independent and fair. The outer signs have fair marginals and correlation c. The sign choices are unavailable to the players. Each side alone has state I/8 for every choice. All measurements use **real matrices in the specified basis**, with no extra phase reference. Each player may process classical outcomes freely, but coherent operations must stay inside that player's allowed blocks. There is no communication. Use a fresh preparation each round.

Initially Alice can combine pairs 1 and 2 and Bob can combine 2 and 3. Then give Alice the option to combine 1 and 3 instead. With the [uniform magic square](SQUARE.md) and Bob's plan below fixed, Alice's optimal scores are

| Alice's access | Win probability |
|---|---:|
| 12 and 3 separately | 8/9 |
| 13 and 2 separately | (7+√(1+c²))/9 |

At c = 1 this is a gain of about 4.60 percentage points. At c = 0 the option is worthless. The price threshold for a unit win payment is (√(1+c²)−1)/9. Bob's complete local statistics are unchanged. Alice's own reply distribution can also stay unchanged. Neither player needs to learn the signs.

## Which parts of the sign law can any allowed experiment see?

For arbitrary many pairs and arbitrary sign law, make a bipartite multigraph. Its vertices are Alice's blocks and Bob's blocks. Pair j is an edge connecting its two blocks. Let S be a subset of pairs. The moment E ∏_{j∈S} sⱼ is observable exactly when **every connected component of the subgraph with just the edges S has an even number of edges**. This describes the linear information available across experiments on fresh draws. Correlations imposed by a prior may allow additional inference.

Indeed each conditional density matrix is

$$(II+ZZ+sXY+sYX)/4.$$

Here letters denote Pauli products between players. A real symmetric block effect is spanned by strings with an even number of Y factors, by transpose symmetry and Pauli orthogonality. Each branch of any classically adaptive block measurement gives a product of such effects. For the S moment one must choose XY or YX on each selected edge. Point the edge towards its Y. Every vertex needs even indegree. Summing indegrees gives necessity. For sufficiency orient the non-tree edges arbitrarily in each component and work up a spanning tree from its leaves, setting the parent edge to fix each child's parity. The root is then even too. The corresponding local Pauli products are real and measurable within their blocks. Multiplying the reported signs isolates that moment. Independent perturbations of the uniform law by a single invisible character give indistinguishable laws, so the missing coordinates genuinely cannot be recovered in general.

In the initial three-edge path the visible nonconstant moments are 12 and 23. Both vanish. The 13 moment is hidden because removing the middle edge disconnects the endpoints. Inferring 13 by multiplying 12 and 23 would require both products from the same draw. Thus **every allowed answer law** initially matches independent signs, which give the separable mixture of matching computational strings. The [classical bound](SquareLocal.lean) applies even if both replan. Changing Alice's grouping exposes 13.

## Exact best response

Use the [four-cell replies](REPLAN.md). Bob uses B₀ = Z₃ and B₁ = X₁X₃, obtainable by separate measurements, and the specified constant last column. Alice can take both row observables equal to Z₃ initially. This wins 8/9. With the new block take

$$A_i=(Z₃+(-1)^i c Y₁Y₃)/√(1+c²),\qquad i=0,1.$$

The two summands without coefficients anticommute and square to identity, so these are real binary observables. Each is traceless. The first two rows still each give two equally likely answers. For any Alice observable A, expansion of the density matrix gives

$$⟨A⊗(B₀±B₁)⟩=\operatorname{Tr}[A(Z₃±c Y₁Y₃)]/8.$$

Even with arbitrary Alice effects the observable is a contraction, so each expression is at most √(1+c²), attained above. The four contested cells contribute at most 2+√(1+c²) expected wins summed over cells. The other five give five.

This covers arbitrary legal replies against Bob's fixed plan. In either first row, if Alice's first two bits differ, changing the second to the first and setting the third to zero gains the last column for sure and sacrifices at most one win across the other columns. The last row can be made perfect by a constant reply. Hence the binary reduction loses nothing under uniform questions. This argument makes no optimality claim for joint replanning after regrouping.

## With all pairs in one block on each side

The visible moments are exactly the even ones. Equivalently the law of the signs modulo simultaneous reversal is recoverable. Alice measures all X₁Xⱼ and Bob all Y₁Yⱼ for j > 1. Each family commutes locally. Multiplying their answers gives s₁sⱼ on each draw. A global reversal conjugates the state and leaves every real effect unchanged.

For m pairs with a common unknown sign, each computational string of weight k has amplitude proportional to (is)^k. Alice applies the real sign (−1)^floor(k/2). Both players reversibly replace the first bit by total parity. The amplitude now depends only on parity, leaving m−1 ordinary Bell pairs tensored with a single quarter-turn pair. For three pairs this permits perfect magic-square play with real measurements even for a fair common sign. Independent fair signs give only 8/9. Each individual pair has exactly the same density matrix in both preparations.

This is an access restriction within complex quantum mechanics. [Distributed imaginarity](https://www.nature.com/articles/s42005-024-01649-y) studies related restrictions. The [phase scan](SQUARE_SCAN.md) allows complex controls. Neither this model nor the hardware benchmark establishes a mechanism for spacetime emergence.

The [enumerator](square_conjugate.py) and [tests](test_square_conjugate.py) check every pair of partitions through four copies against direct Pauli expansion, the path obstruction, the payoff operators and the decoder through ten copies.

[Turning visibility into a winning strategy](SQUARE_ACCESS.md) gives an exact threshold with local feedback and a four-pair example where waiting for one sign matters.

[Lean](SquareConjugate.lean) checks the characterization of sign vectors modulo simultaneous reversal, the reconstruction from local sign products, and both modular phase-correction identities. The quantum and graph arguments remain written proofs.
