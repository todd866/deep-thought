# Which loops reveal alignment?

Take the [quarter-turn game](SQUARE_LAG.md) with a fresh pair of preparations for each edge of a finite graph. A vertex gets a private independent fair sign g. Give edge ij the hidden sign h = gᵢgⱼ, used for both readings on that edge. Radius squared ρ is constant. Each edge has an independent uniform starting angle. Conditional on all hidden variables the preparations are independent. A new block redraws the signs and angles. Readers have A,C,D only, with no access to B, the generating devices or extra copies. Each edge is used once per block.

**A set of edges carries information about ρ exactly when it contains a cycle.** This concerns the entire reduced quantum state. In a ring of length k, deleting any one edge destroys the information. The smallest informative set has size equal to the graph's girth. A tree with arbitrarily many vertices carries none.

## From a graph to a joint state

Even joint readers can start with the [common logical eigenbasis](SQUARE_REPEAT.md). Write x,y for the X and reversed Y signs of the first reading, a,b for the second. At coordinates (u,v) the first outcome probability is (5 + hx(1+u) + y(1+v))/20. At the second reading the coordinates are (−v,u). Multiply the two conditional probabilities and average over the starting angle. The full pair law is A + h Bρ, where

$$A=((5+y)(5+b)+xa)/400,$$
$$B_ρ=[2x(5+b)+2a(5+y)+ρ(xb−ya)]/800.$$

Uniform private shifts by multiples of a quarter turn reproduce this average at every fixed starting angle. For worst-path lower bounds it suffices to use independent uniform angles. The same expansion applies to all 16 outcomes. Because every state is diagonal in the same basis, a measurement over any number of edges and blocks amounts to processing the basis outcomes. No entangled measurement on these systems can recover a difference absent from the law.

Expand the product over edges, choosing B on a subset F and A elsewhere. Its coefficient is the expectation of the product of the h signs on F. Each vertex sign appears to the power of its degree in F, so the coefficient is one if all degrees are even and zero otherwise. The surviving subsets form the binary cycle space. On a forest only the empty subset survives. If h were independently fair on every edge, only the empty subset would survive even on a ring.

For a cycle of length k, measure the [randomly ordered signed product W](SQUARE_LAG.md) on one edge and only the first X sign on each other edge. Their conditional means given h are hρ/50 and h/5 respectively. Multiplication cancels every vertex sign, leaving expectation ρ/(50·5^(k−1)). This local procedure witnesses a difference for any two distinct radii. Extra edges can be ignored.

More generally attach fixed signs t to edges and use hᵢⱼ = tᵢⱼgᵢgⱼ. The cycle statistic picks up the product of t around the loop. Using first X on all k edges separately gives that product divided by 5^k. These loop products determine the edge signs up to vertex sign changes. Choose a spanning forest and recursively change vertex signs to make every tree edge positive. Each remaining edge now equals the product around its fundamental cycle. This is a discrete model of holonomy. The graph and the coupling law are assumptions.

## How expensive is a single loop?

Distinguish ρ = 0 from ρ = 1 with equal priors on a ring of k edges with positive loop sign. Count independent blocks, each costing 2k preparations. The figures apply to joint access and fresh uniform angles. The two rows k = 1 and 2 below allow a self-loop and two parallel edges.

| k | Necessary for 75% | Sufficient for 75% |
|---:|---:|---:|
| 1 | 605 | 26,855 |
| 2 | 5,522 | 138,608 |
| 4 | 520,891 | 9,193,857 |
| 8 | 6,517,893,973 | 104,789,145,583 |
| 12 | 103,881,913,372,455 | 1,662,502,747,448,079 |

Let Q be the product of the A laws. Relative to Q the block densities are 1 + Lρ with Lρ the product of Bρ/A. Summing the 16 terms gives

$$I_{00}=I_{01}=28942/361675,\quad I_{11}=30721841/379758750,\quad I_{rs}=\sum B_r B_s/A.$$

The largest absolute Bρ/A for the two alternatives is r = 8/17. Put D = L₁−L₀ and Δ = I₁₁^k − I₀₀^k. Independence under Q gives E_Q[D²] = Δ. The means of D under the two alternatives are 0 and Δ, and each variance is at most (1+r^k)Δ. Thresholding the sample average at Δ/2 and applying Chebyshev gives the sufficient count 16(1+r^k)/Δ rounded up.

The sum of squared differences of square roots of the block probabilities is at most Δ/[4(1−r^k)] by rationalizing the difference. For N blocks it grows at most N-fold since the affinity (sum of products of square roots) multiplies. Total variation squared is at most this squared distance by Cauchy–Schwarz. Success of 75% requires total variation at least 1/2, giving N ≥ (1−r^k)/Δ.

Both bounds have the same exponential rate. The kth root of the optimal block count tends to 1/I₁₁, about 12.36. This rate depends on the readout strengths. The exact disappearance on forests follows from the sign symmetry.

Run `python3 -B -m models.square_frame` for the [rational bounds](square_frame.py). The [tests](test_square_frame.py) independently multiply the sign laws, enumerate triangle assignments and check the decision statistic on short rings. The general argument is written mathematics.

[Wrapping the grid into a torus](SQUARE_FLUX.md) separates local alignment from a sign carried around the periodic direction.
