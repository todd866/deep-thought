# One hidden qubit removes the four-reader obstruction

The [single filled triangle](SQUARE_VETO.md) requires a local dimension of at least three for pure complete outputs. Four visible qubits and **one hidden qubit** suffice if the encoder may distribute a pure state on all five. The hidden qubit itself has exactly the same state for every logical input. This is the smallest hidden dimension in this pure preparation model. An unaccounted classical mixture would also invalidate the four-party purity assumption.

## An explicit encoding

Use three commuting Pauli products in reader order ABCD,

$$G_1=XXXI,\quad G_2=XXIX,\quad G_3=ZIZZ.$$

The first two commute directly and each anticommutes with the third on two sites. No nonempty product is scalar. For each sign $s=±1$, the projector $Π_s=\prod_k(I+sG_k)/8$ has trace two and its range is the common sign space. Let $ρ_s=Π_s/2$.

The difference is $(G_1+G_2+G_3+G_1G_2G_3)/8$. The supports are ABC, ABD, ACD and ACD respectively. Every pair and BCD have identical reductions because each term has a traceless factor outside the group. Each other triple can measure its own generator and distinguish the signs perfectly.

Choose an orthonormal basis $e_{s,0},e_{s,1}$ in each sign space. Encode logical label $s$ as

$$C_s=(e_{s,0}|0⟩_E+e_{s,1}|1⟩_E)/√2.$$

Tracing E gives $ρ_s$. Tracing ABCD leaves $I/2$ even on an arbitrary normalised superposition of the two codewords, since their visible supports are orthogonal. The [swapped amplitudes](SQUARE_AUDIENCE.md) $(2,1)/√5$ and $(1,2)/√5$ give overlap $4/5$, echo $43/45$ and visible difference $3(ρ_+-ρ_-)/5$. Thus all visible guessing probabilities and the echo match the ternary example. Two-copy data can tell them apart. The half squared Hilbert–Schmidt distance on ABCD is $9/50$ here and $9/25$ for the pure ternary example.

## Repairing the test for arbitrary mixed outputs

Write $D>0$ for the full visible trace distance, $J_S$ for half the squared Hilbert–Schmidt distance of the visible reductions, and $g_i$ for an achieved nonnegative guessing advantage on the triple missing $i$. For $T=BCD$ and $c=\sum_{i∈T}1/m_i$, the [pure test](SQUARE_SHADOW.md) has the following replacement:

$$\sum_i g_i^2 ≤ (4-c)D^2+J_T+\sum_i J_{Ai}+4(D^2-J_{ABCD}).$$

To prove it, divide the positive and negative parts of the full difference by D to get two density matrices P,Q on orthogonal supports. All normalised reduced differences still equal $P_S-Q_S$. Put $M_S=(Tr(P_S^2)+Tr(Q_S^2))/2=h_S+L_S$ as in the pure calculation. Now $M_{ABCD}=J_{ABCD}/D^2$.

For any state R and complementary cuts S and U,

$$|Tr(R_S^2)-Tr(R_U^2)|≤1-Tr(R^2).$$

Indeed on two identical copies the swaps have simultaneous signs $a,b$, with $|a-b|=1-ab$. Average and use the triangle inequality. Thus every replacement of $M_S$ by $M_U$ costs at most $1-M_{ABCD}$. The shadow expansion uses four replacements, once for A versus T and once per pair $Ai$ versus its complement. All other inequalities in the pure proof hold for mixed P,Q. Multiplication by $D^2$ gives the result. If $c≤1$ the claim follows from $g_i≤D$ directly.

Consequently an exact veto with three qubits B,C,D forces $J_{ABCD}/D^2≤7/8$ even with unrestricted A. The explicit hidden construction has ratio $1/2$. The bound need not be sharp. The ratio measures purity of the normalised difference parts, not the purity of either branch. A negative certificate uses an **upper** bound on D and a **lower** bound on the full J, unlike the earlier pure-state test.

[Exact checks](test_square_hidden.py) construct both sign spaces, trace every visible group and the hidden qubit, and distinguish the two tests. These calculations determine compatibility under the stated resources. They cannot identify the physical location or origin of an unobserved system.

[Purity bounds](SQUARE_PURITY.md) force the uniform mixture within these sign spaces and improve the general four-qubit upper bound to 2/3.
