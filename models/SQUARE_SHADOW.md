# A noisy dimension test that leaves the indispensable reader unrestricted

Use the [four-reader experiment](SQUARE_VETO.md) with two pure joint outputs of nonzero trace distance. Let $x_S$ denote each group's trace distance divided by the full distance. Set $T=BCD$. Reader A can have any finite dimension. If B,C,D have local dimensions $m_i≥2$, then

$$x_T^2 + \sum_{i∈T}\big(x_{Ai}^2+1-x_{ABCD∖i}^2\big) ≥ \sum_{i∈T}1/m_i-1.$$

This allows leakage on all nominally private groups and imperfect discrimination on all winning triples. For three qubits the right side is $1/2$. At the exact veto pattern the left side vanishes. Even two qubits among B,C,D and an arbitrarily large finite third reader would give a strictly positive right side. In particular, if B,C,D have at most three levels each, all three need three levels regardless of A. Smaller systems can be padded to dimension two.

## A test using intervals

Suppose the full audience guesses a fair input with optimal success 80%. Give BCD an upper bound of 53%, each pair containing A an upper bound of 56%, and each triple containing A a lower bound of 78.5%. The left side is at most

$$ (1/10)^2+3((1/5)^2+1-(19/20)^2)=169/400 < 1/2.$$

This rules out the three-qubit budget for B,C,D under the model. In contrast the [ternary construction](SQUARE_VETO.md) meets these intervals. A poor decoder's observed score supplies no upper bound on the optimal one. Use certified bounds on the states or measurements that bound the optimum, and simultaneous coverage for statistical intervals.

The [rational checker](square_shadow.py) accepts bounds on the raw guessing advantages $2p-1$. It clears the common denominator before bounding the expression, so the full advantage can itself range over a positive interval. A nonnegative result only means this inequality did not exclude the budget.

## Derivation

As before, take the two orthogonal eigenvectors P,Q of the difference of the output states. Their reduced trace distances are $x_S$. Write

$$h_S=Tr(P_S Q_S),\qquad L_S=\tfrac12 Tr((P_S-Q_S)^2),$$

using reduced density matrices. Then $L_S≤x_S^2$ because the positive and negative eigenvalues of the difference each have total absolute mass $x_S$. Also $h_S≤1-x_S^2$ by convexity of squared trace distance applied to independent pure decompositions. Since marginal purities of a pure state agree across a cut, $h_S+L_S=h_{S^c}+L_{S^c}$.

Apply the [shadow inequality of Rains](https://arxiv.org/pdf/1802.00783#page=15) to P,Q. Directly, take the expectation on $P⊗Q$ of $(I+F_A)\prod_{i∈T}(I-F_i)$, where $F_i$ swaps copies of site $i$. The commuting factors are positive and each subset swap has expectation $h_S$. The full overlap vanishes. Pairing complementary terms gives

$$0≤1+L_T-L_A+\sum_{i∈T}(L_{Ai}-L_{T∖i}+h_{ABCD∖i}-h_i).$$

To bound the negative terms, put $M_i=(P_i+Q_i)/2$. Then $h_i=Tr(M_i^2)-L_i/2≥1/m_i-L_i/2$. Moreover

$$L_{ij}≥L_i/m_j+L_j/m_i.$$

Indeed the difference on $ij$ has orthogonal Hilbert–Schmidt components $(P_i-Q_i)⊗I_j/m_j$ and $I_i/m_i⊗(P_j-Q_j)$ plus a remainder with zero partial traces. If the proposed bound is nontrivial, the reciprocal sum exceeds one. Each reciprocal is at most one half, so the other two sum to at least one half. Consequently $\sum_i(L_{T∖i}+h_i)≥\sum_i 1/m_i$. Dropping $-L_A$ and applying the upper bounds yields the test. When the reciprocal sum is at most one, nonnegativity of the left side suffices.

[Checks](test_square_shadow.py) evaluate the swap expansion and the marginal inequalities on integer pure-state examples and test strict and boundary decisions. The derivation assumes pure complete outputs. An unobserved extra share changes the model.

## Avoiding upper bounds on decoding performance

The derivation only used $x_T^2$ and $x_{Ai}^2$ to upper-bound the corresponding $L$ terms. Keep those terms instead. For the actual branch states $R,U$ define $J_S=Tr((R_S-U_S)^2)/2$. Since $R-U$ is the full trace distance times the eigenprojector difference, $J_S=J_{ABCD} L_S$ and $J_{ABCD}$ is the full squared trace distance. Each J is half the sum of two same-branch swap expectations minus the cross-branch swap expectation. This requires independent copies of the stated conditional preparations.

Let $g_i$ be an achieved nonnegative guessing advantage on the triple missing $i$. After clearing denominators a necessary condition is

$$ (4-\sum_i1/m_i) J_{ABCD}+J_T+\sum_i J_{Ai} ≥ \sum_i g_i^2.$$

For exclusion use upper bounds on the five J values and lower bounds on the three achieved advantages. In the ternary example at full distance $3/5$, the small-group terms vanish and the three full-strength decoders attain $3/5$. For a proposed qubit budget the two sides are $9/10$ and $27/25$. Even allowing $J_{ABCD}≤37/100$, each small-group $J≤1/100$ and each $g_i≥57/100$ gives $9650/10000<9747/10000$. These are example tolerances, not hardware observations.

[One hidden qubit](SQUARE_HIDDEN.md) realises the forbidden pure pattern with four visible qubits. The mixed-state checker includes a correction for this possibility.
