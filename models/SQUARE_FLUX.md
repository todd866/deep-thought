# A sign visible only around the torus

Wrap an L by M square grid in both directions, L,M ≥ 3. Give every edge the [quarter-turn pair](SQUARE_FRAME.md) with squared radius fixed at one. Choose a single fair sign T for the entire experiment. On the M edges crossing the horizontal periodic boundary put h = T gᵢgⱼ. Elsewhere put h = gᵢgⱼ. In each block redraw all independent fair vertex signs and all independent uniform starting phases. Readers have the A,C,D subsystems for all edges, two preparations per edge, with the fixed quarter-turn gap.

Every elementary square has positive sign product in either world. **The accessible states differ on a set of edges exactly when it contains a loop of odd horizontal winding.** Thus a small square can reveal alignment in the earlier game and still tell the reader nothing about T. Here the two worlds have the same torus and different sign transport around it. The test cannot identify the underlying space from scratch.

If every cycle crosses the seam evenly, assign signs along a spanning forest to absorb the seam. The assignments also work on every remaining edge because its fundamental cycle has even crossing parity. Multiplying the fair vertex signs by these fixed signs preserves their law. Conversely the product of the first X signs around a simple odd-winding cycle of length k has mean T/5^k. Any odd-winding closed walk contains such a cycle by splitting at repeated vertices.

The same argument works one dimension higher. Place fair signs on edges of a finite cell complex and multiply the boundary signs of each face to get its hidden sign. Twist selected faces by T, requiring an even number of twists on each three-cell boundary. An observed set detects T exactly when it contains a mod-two closed surface (a face chain with zero boundary) pairing oddly with the twist. Indeed the twist vector restricted to observed faces can be absorbed by changing edge signs precisely when it lies in the image of the transposed boundary matrix, the orthogonal complement of the kernel of the boundary matrix. A product of first X signs witnesses any odd pairing. The cost bounds below concern the grid only.

## What even an ideal reader must pay

With all edges available the following are bounds on independent blocks for 75% success, allowing joint measurement across the accessible systems. Each block uses 4LM preparations.

| Square side | Necessary | Sufficient |
|---:|---:|---:|
| 3 | 114 | 2,519 |
| 4 | 895 | 23,348 |
| 8 | 5,435,453 | 272,555,168 |
| 12 | 44,045,506,089 | 4,242,339,004,707 |

Use the full diagonal outcome law A+hB from [the sign calculation](SQUARE_FRAME.md), with B = B₁. Put p = ∑ B²/A = 30721841/379758750. Across one row the density relative to the product A law is 1+TS for S the product of B/A. Under the product law S is symmetric by flipping the two X signs on one edge. Consequently given T its mean is Tp^L and its second moment is p^L. Rows are independent conditional on T after ignoring vertical edges. The sign of the sum over NM rows has error at most 1/(NMp^L) by Chebyshev. This gives the sufficient bound.

### Replace observations by occasional perfect signs

For the lower bound, condition on all other channel outputs and write m for the conditional mean of one edge sign h and c for its conditional covariance with T. The change in posterior mean of T upon seeing outcome o is cB(o)/(A(o)+mB(o)). Its expected square is bounded by

$$c²∑ B²/(A+mB) = c²∑ (B²/A)/(1−m²(B/A)²) ≤ c²p/(1−m²).$$

Pairing opposite B values gives the equality. The right side is exactly the expected squared change from revealing h with probability p and otherwise returning a blank, since regression on a binary variable is affine. When |m|=1 both changes vanish. Conditional independence given h permits this comparison with all other outputs held fixed. Replacing channels one by one thus increases or preserves the expected squared posterior mean. This argument compares this particular information measure.

With independent reveals, the posterior mean is zero unless some block has a revealed odd-winding cycle, in which case its magnitude is one. This follows from the spanning forest argument and fresh vertex signs in every block. A 75% success rate requires expected absolute posterior mean at least 1/2 and therefore expected square at least 1/4.

### Count paths that can wrap

Orient a simple odd-winding cycle to have positive horizontal winding. Start on a rightward seam edge. In lifted coordinates a prefix first reaches displacement L, with no repeated edge. For one specified initial seam edge the probability of such a prefix is bounded by the sum of p^length over these prefixes. Extend the sum to all first-hit walks without immediate reversal. Repeated-edge walks in this larger sum are only counting weights.

Let z = 21/2 and w(d) = 1−p z^(−dₓ) for each unit direction d. All four weights are positive. Direct substitution gives

$$∑_{e ≠ −d} p z^{eₓ} w(e) ≤ w(d).$$

Thus a prefix of length n, displacement x and final direction d has weight p^n z^x w(d) at least the sum of its children’s weights. Stop expanding at first hits and then let the depth increase. Every first hit ends rightward, as does the initial edge. Cancelling the common direction weight bounds the first-hit sum by p z^(1−L). A union bound over NM seam edges gives the necessary count N ≥ z^(L−1)/(4Mp). On square grids both bounds grow exponentially in the side length despite simultaneous access to all edges.

The [rational calculation](square_flux.py) reproduces the counts. The [tests](test_square_flux.py) compare the vertex-sign and cycle criteria on all 262,144 edge subsets of the 3 by 3 torus, sum the exact reveal probability there, and check the row moments and walk inequalities. The proofs for arbitrary sizes are written arguments.

The surface test uses a periodic 2 by 2 by 2 grid. Twist the two horizontal faces based at x = y = 0, one at each height. Elimination over the binary field gives 1,024 closed face chains, of which 512 pair oddly. Each cube boundary and all its subsets hide T. Either horizontal layer of four faces reveals it, and no smaller set does.

[Holding the signs across repeated preparations](SQUARE_MEMBRANE.md) changes the cost of reading a global sign in arbitrary dimension.

[Lean](SquareMask.lean) verifies the binary separation criterion for a finite list of mask changes. The application to geometric cycles and the probability bounds remain written arguments.
