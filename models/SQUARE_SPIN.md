# A pure-component constraint lowers the four-qubit ceiling to 5/8

Use the exact [veto and normalised labels](SQUARE_PURITY.md) P,Q on four qubits. All pairs and $T=BCD$ are private. The other three triples distinguish the labels perfectly. Write $M=(Tr(P^2)+Tr(Q^2))/2$ and B for the squared Pauli weight supported exactly on T in their common reduction $τ$. The [earlier certificate](SQUARE_PURITY.md) gives $12M+B≤8$. We show **$4M-2≤B$**, hence $M≤5/8$. The known construction reaches $1/2$.

## A symmetry on the winning triples

The spin flip on n qubits is complex conjugation in the computational basis followed by $Y^{⊗n}$. On density matrices it negates each odd-weight Pauli term and preserves each even-weight term. It commutes with reduction to a subset, using the corresponding number of factors there.

For a winning triple S, $P_S-Q_S$ has only weight-three terms because every proper subset is private. The spin flip therefore negates this difference. Its positive and negative parts are exactly $P_S,Q_S$ since their supports are orthogonal. The flip exchanges them. In particular all one-site marginals are maximally mixed since they agree and the flip exchanges them.

Let p be any unit vector in the support of P. Its reduction on each winning triple is supported in the label's reduction there, as follows by bounding the projector onto p by a finite multiple of P. The flipped vector has the opposite triple support. Thus p and its flip are perfectly distinguishable on all three winning triples and globally. The same reasoning holds inside Q.

## The fourth triple for each pure component

For p let $a_i$ be the sum of squared Pauli expectations supported exactly on site i, and $t_i$ the corresponding sum supported exactly on the triple missing i. The sum of all odd weights is eight since p is pure and orthogonal to its flip. For each $i∈T$ the odd weight within the triple missing i is half its total weight by orthogonality to the flipped reduction. The triple purity equals the complementary site purity $(1+a_i)/2$. Consequently

$$\sum_{j≠i}a_j+t_i=2(1+a_i).$$

Adding the three equations gives $\sum_{i∈T}t_i=6-3a_A$. Subtracting from the global odd sum yields $t_A+\sum_{i∈T}a_i=2(1+a_A)$. Hence the fourth triple also has half its weight odd. Its reduction and its flip have zero overlap. This concerns **p and its spin flip**, not the two mixed labels whose T reductions agree.

## A large eigenvalue would require visible asymmetry

Take a largest eigenvalue λ of either label with unit eigenvector p. Let E project onto the support of its T reduction. Its rank is at most two because A is a qubit. The flipped projector F is orthogonal to E by the previous step. Since $Tr(Eτ)≥λ$, one has $Tr((E-F)τ)≥2λ-1$.

Write $τ_o$ for half the difference between τ and its flip. Only weight-three terms survive because the singles are maximally mixed, so $Tr(τ_o^2)=B/8$. The even part has zero pairing with $E-F$. For $λ≥1/2$, Hilbert–Schmidt Cauchy–Schwarz gives

$$(2λ-1)^2≤Tr((E-F)^2)Tr(τ_o^2)≤B/2.$$

The purity of this label is at most $λ^2+(1-λ)^2≤1/2+B/4$. When $λ<1/2$ the purity is at most λ. Averaging proves the claim.

[Exact tests](test_square_spin.py) check the odd-weight identity, spin support and the spectral estimate. The bound is a written proof. It requires the exact access pattern and four qubits. It leaves the optimum between 1/2 and 5/8.

[The rigidity argument](SQUARE_RIGID.md) closes this gap. In the exact four-qubit model the labels are spin flips and the optimal mean purity is 1/2.

[Lean](SquareSpin.lean) verifies the fourth-triple arithmetic, the grouped linear certificate and the final 5/8 inequality in common integer units. The operator and spectral reductions are written arguments.
