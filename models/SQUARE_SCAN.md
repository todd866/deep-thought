# A phase error can look exactly like an unread record

Keep the [four-branch preparation and measurements](SQUARE.md). Compare two preparations where the external register starts blank.

* Write the first bit into the register, producing branch vectors $(a,a,b,b)$ with $a,b$ orthogonal.
* Leave it blank and apply a quarter turn on Alice's last two basis states, producing $(a,a,ia,ia)$.

Every original joint answer probability agrees, including the losing answers. The projectors are real so only the real parts of the Gram entries contribute, and these are identical. Both plans win $7/9$. Yet in the second preparation every branch gives the register the same density operator. Undoing the quarter turn on Alice alone gives perfect play in that case and leaves the copied case at $7/9$. This single intervention distinguishes the two hypotheses without accessing the register.

## Four settings recover the missing geometry

Assume repeatable preparations with unit branch vectors and trusted measurements. Write $G_{xy}=\langle e_x|e_y\rangle$. Before play Alice applies a diagonal unitary with entries $i^{z_x}$ in computational order. Bob makes no change. Use these rows of quarter turns, including the original setting.

| Setting | 00 | 01 | 10 | 11 |
|---|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 0 | 1 | 3 |
| 2 | 0 | 1 | 0 | 3 |
| 3 | 0 | 1 | 1 | 2 |

Keep the score by question pair. In zero-based indexing, rows 1 and 2 give the same win probability in each column. Columns 1, 0, 2 correspond respectively to XOR masks 1, 2, 3. Row 0 always wins. For each mask $m$ the two unordered pairs $x<y=x\oplus m$ give

$$4p_{zm}-2=\sum_{x<y=x\oplus m}\operatorname{Re}(i^{z_y-z_x}G_{xy}).$$

This follows by inserting the diagonal phases into the signed permutation correlations. In each mask order the two edges by lower index, taking real then imaginary coordinates. Each row of the resulting matrix $D_m$ concatenates two signed unit coordinate vectors. For exponents 0, 1, 2, 3 they are $(1,0),(0,-1),(-1,0),(0,1)$. Direct multiplication gives $D_m^T D_m=2I$. Thus apply $D_m^T/2$ to the four centred scores above. If every probability is accurate to $\epsilon$, each recovered real coordinate is accurate to $4\epsilon$ because each column has two nonzero entries.

Four settings are minimal for arbitrary register dimension using only these win probabilities and diagonal phases. The six complex entries vary over a real open set near the identity Gram matrix, since small Hermitian perturbations with zero diagonal preserve positivity. Three fixed settings give at most nine independent real linear measurements. Even adaptive exact choices leave a nonzero kernel along the transcript at the identity. Small perturbations in that kernel reproduce the same choices and scores.

## What the scan identifies

Magnitudes determine pairwise distinguishability of pure register states. A nonzero triangle product $G_{xy}G_{yz}G_{zx}$ also captures a phase invariant under independent branch rephasing. Choosing phases to make all nonzero overlaps positive is possible exactly when **every cycle** has positive real product. Necessity follows by cancellation. For sufficiency, fix phases along a spanning forest and use each remaining edge's cycle to force its sign and phase. When some overlaps vanish, triangles alone can miss a four-cycle.

For example, take four real vectors $(1,0),(1,1)/\sqrt2,(0,1),(-1,1)/\sqrt2$. Opposite overlaps vanish and the product around the square is $-1/4$. No phase calibration makes all four edges positive. This obstruction concerns one calibration family. [Changing the strategy](REPLAN.md) allows other responses.

The scan identifies the Gram matrix within this model. It cannot locate the physical register, identify who read it, or demonstrate irreversible dynamics. No experimental phase scan is claimed. [Decoder](square_scan.py) and [projector tests](test_square_scan.py) check the twelve independent coordinates and the matched examples. Finite samples may yield estimates outside the positive semidefinite cone.

[Keeping the full replies](SQUARE_REPLIES.md) reduces the minimum to two settings and removes the need for a controlled phase gate in the scan.

[Lean](SquareScan.lean) verifies inversion and the coordinate error bound for the three specified integer matrices in common units. It also proves uniqueness of the imaginary coordinate given the real part, the second projection and a positive sine numerator. The projector derivation and minimality argument are separate.

[Mixed targets](SQUARE_MIXED.md) can give identical transcripts even under repeated writes while differing in how much information a reader can recover locally.

[Real measurements across several pairs](SQUARE_CONJUGATE.md) can reveal relative phases without adding a complex control.
