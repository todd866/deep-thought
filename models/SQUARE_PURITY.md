# How much mixing does the veto require?

For the [hidden-qubit example](SQUARE_HIDDEN.md), can a biased hidden state do the same job? The answer depends on which aspects of the encoding are fixed. The specified sign spaces force the uniform mixture. For arbitrary four-qubit encodings the following argument narrows the remaining range.

Use the positive and negative parts P,Q of the visible difference divided by its trace distance D. They are orthogonal density matrices. On a group S write $M_S$ for their mean purity, $h_S=Tr(P_S Q_S)$ and $L_S=M_S-h_S$. Then $M_{ABCD}=J_{ABCD}/D^2$, a ratio measurable on visible states. The exact veto requires equal reductions on BCD and all pairs, with perfect sign discrimination on ABC, ABD and ACD.

## Rigidity inside the two sign spaces

Suppose P and Q are supported in the all-plus and all-minus spaces of $G_1=XXXI,G_2=XXIX,G_3=ZIZZ$ respectively. The following logical Pauli operators commute with all generators. Their restrictions to either two-dimensional space are pairwise anticommuting Hermitian involutions and span the traceless observables there.

| Logical operator R | Multiply by | Support of R | Support of product |
|---|---|---|---|
| ZZII | G3 | AB | BCD |
| IXII | G1 | B | AC |
| ZYII | G3 | AB | BCD |

Every listed support is private. Equality of the two R expectations follows from the third column. The fourth column gives equality after multiplying by the generator, which changes the sign of just the Q expectation. Both expectations must vanish. Hence $P=Π_+/2$ and $Q=Π_-/2$. Each pure purification of either label has two equal Schmidt weights. A single purifying qubit must be maximally mixed. This conclusion refers to the logical labels, and need not describe a purification of arbitrary physical branches with the same difference.

If all listed supports have trace distance at most ε between the normalised labels, both the sum and difference of each pair of expectations have magnitude at most $2ε$. Squaring and adding gives a sum of squares at most $4ε^2$ per axis. The qubit purity formula therefore gives $M_{ABCD}≤1/2+3ε^2$. The sign-space assumption stays exact.

## A certificate without fixed generators

For arbitrary four visible qubits the exact veto implies **$M_{ABCD}≤2/3$**, improving the earlier 7/8 bound for this dimension. The known construction reaches 1/2. The pure-component argument linked below tightens this interval.

Index subsets by masks A=1, B=2, C=4, D=8. For an array V define $W_j(V)=\sum_s(-1)^{|j∩s|}V_s$. Both $W_j(M)$ and $W_j(h)$ are nonnegative by the [two-copy swap argument](SQUARE_SHADOW.md), using the two same-state experiments for M and the cross experiment for h. Also

$$B=\sum_{s⊆14}(-1)^{3-|s|}2^{|s|}M_s≥0.$$

Expanding the qubit reductions in the Pauli basis shows that B sums the mean squared expectations of strings supported exactly on BCD. Each one-site purity is at least 1/2. Combine these nonnegative terms:

$$6\sum_{j∈\{7,11,13,15\}} W_j(M)+B+28(M_1-1/2)+14\sum_{i∈\{2,4,8\}}(M_i-1/2)
+4\sum_{j∈\{3,5,9\}} W_j(h)+8W_{14}(h).$$

Let $T=BCD$. Expanding gives exactly

$$8-12M_{ABCD}+4h_{ABCD}+4L_A+20L_T+12\sum_{i∈T}(L_{Ai}+h_{ABCD∖i})+4\sum_{i∈T}(L_i-L_{T∖i}).$$

The last sum is nonpositive since $L_{ij}≥(L_i+L_j)/2$ for qubits. Full overlap is zero. Under the exact veto all the remaining leakage and winning-triple overlap terms vanish, giving the claimed bound. With imperfect groups one can retain their terms, using $L_S≤x_S^2$ and $h_S≤1-x_S^2$ for normalised trace distances $x_S$.

The coefficients were found by linear programming on necessary inequalities. [Exact checks](test_square_purity.py) expand the certificate on every coordinate independently and check the logical Pauli relations. The linear programme itself does not certify that a state attains its optimum.

[The pure-component argument](SQUARE_SPIN.md) improves the unrestricted four-qubit ceiling to 5/8 under the same exact access conditions.

[The sharp four-qubit bound](SQUARE_RIGID.md) now shows that 1/2 is optimal even without specifying the sign spaces.
