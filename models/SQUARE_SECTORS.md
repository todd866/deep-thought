# The purity cost of unequal access when parity is recorded

Keep the [two variable triples](SQUARE_TWINS.md). All pairs are private, ABC and ABD retain full advantage, and the fractions available to ACD and BCD are e and f. Let $δ=|e-f|$. Use normalised difference labels P and Q.

Suppose both labels are block diagonal in the same AB parity, after arbitrary fixed local basis choices on A and B. This holds, for example, if parity was copied into a register which is then traced out. Under this assumption the maximum mean label purity is exactly

$$F(δ)=1-δ+δ^2/2.$$

For example, at full success 80% and partial successes 74% and 62%, $δ=0.4$. Each label has purity at most 0.68 and the sector construction attains this. A shared parity basis suffices. No assumption is needed about the phases or entanglement inside the blocks.

## The upper bound

The probabilities of the parity sectors agree across labels because AB is private. Call them $1-b,b$ with $b≤1/2$, interchanging the two sectors if necessary. Conditional on parity g the AB basis states have the form $|a,a⊕g⟩$. Discarding either member kills all terms connecting different a. Thus within a sector ACD and BCD have identical discrimination problems after a known bit flip.

After aligning the two triples for the heavier sector, their label differences have the form $H+K$ and $H+XKX$, with H the common heavy contribution, K the light contribution and X the bit flip on the remaining qubit. Since $\|K\|_1≤2b$, the reverse triangle inequality gives $δ≤2b$. Each label's purity is at most $(1-b)^2+b^2$ by summing squared block weights. This decreases up to $b=1/2$, proving the bound. The [two-sector construction](SQUARE_TWINS.md) has $b=δ/2$ and rank-one occupied blocks. The argument for the upper bound only needs equal parity probabilities, not the two full-strength triples.

## If the sectors can interfere

Let $P',Q'$ be obtained by removing the off-diagonal parity blocks and define

$$C=(\|P-P'\|_2^2+\|Q-Q'\|_2^2)/2.$$

This is the decrease in mean purity under parity dephasing by orthogonality of the blocks. Write M for the original mean purity. If the post-dephasing imbalance $δ'$ is measured on these same labels, then $M≤F(δ')+C$. Keep the original normalisation. Renormalising by a new full-group distance after the operation can invalidate this comparison.

Even without that measurement,

$$M≤F(δ)+4\sqrt C+C.$$

Indeed after discarding B the dephasing becomes dephasing A in the chosen basis. It cannot increase the ACD distance, and similarly for BCD. Each decrease is at most half the sum of the two trace norms of the removed blocks, hence at most $4\sqrt C$ by dimension sixteen and Cauchy–Schwarz. Since both changes have the same sign, $|δ'-δ|≤4\sqrt C$. The derivative of F has magnitude at most one on the unit interval. This proves the inequality.

Consequently an excess $x=M-F(δ)>0$ would require $C≥(\sqrt{4+x}-2)^2$ for **every** local choice of parity. This necessary condition does not establish that such an excess occurs.

[Tests](test_square_sectors.py) verify the algebra on rational grids and check dephasing directly on coherent matrices. The unrestricted optimum off the diagonal remains open.

[Matched preparations](SQUARE_BASIS.md) agree on every group score and both purities, yet only one is invariant under a local parity dephasing in some basis.
