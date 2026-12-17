# An odd loop helps calibration and costs coordination

Use one finite ring of $n≥3$ vertices and positive edge weights $w_i$ summing to one. Compare two different experiments. In the [oscillator network](SQUARE_NETWORK.md) the measured products identify the positive bank means on odd rings. In the private cue game below an odd ring forces a loss. On even rings the product equations leave a free alternating scale while the game attains its ideal score.

On an odd ring let $D$ be the shortfall in optimal win probability from $Q=(2+\sqrt2)/4$. Let $K$ be the worst absolute error in one reconstructed log mean per unit weighted root mean square error of the log products. With the same weights for game sampling and calibration error,

$$
\frac{\sqrt2}{32}(1-1/\sqrt2) ≤ D K^2 ≤ \frac{\sqrt2 π^2}{1024}.
$$

Both constants are sharp as limits. The topology decides whether the two effects occur. Their sizes depend on how the ring is weighted.

## The game and its exact optimum

Choose an edge with probabilities $w_i$. Give Alice the edge and a fresh fair sign. Give Bob a uniformly selected endpoint as a private cue, then an independently selected uniform endpoint of the same edge as his question. These endpoints may coincide. Require the answer product to be positive at the first endpoint in the public edge ordering and equal to Alice's sign at the second. Keep the independent preparation, absence of communication and projective qubit rules of the [triangle game](SQUARE_SWAP.md). Each cue allows its own plane, containing both possible leaf settings and the center setting.

A bipartite graph attains $Q$ by using the same two orthogonal axes according to the vertex coloring. For an odd ring,

$$
D=\frac{\sqrt2}{8}\min_{0≤x_i≤π/2,\ \sum x_i=π/2}
\sum_i w_i(1-\cos(x_i/2)).
$$

Indeed, the [edge bound](SQUARE_SWAP.md#an-edge-estimate) applies locally since the two possible cues are equiprobable on each edge. Transport the rounded ordered frames around the ring. An odd number of signed swaps gives a signed swap, sending the starting frame to an orthogonal vector in the direct sum. The sum of angular distances is at least $π/2$, even after clipping each at $π/2$. Reducing the sum to equality only decreases the cost.

For attainment set successive planar center lines apart by $π/2-x_i$. Their total turn is $(n-1)π/2$, a multiple of $π$, so the lines close. In local signed representatives take the two centers at 0 and $π/2-x_i$. The leaves pointing toward the opposite endpoints have angles $π/2-x_i/2$ and $-x_i/2$ respectively. The two averaged axes have length $\cos(x_i/4)$ and angle $π/2-x_i/2$. Alice can use the transposed normalized sum and difference on a Bell pair, giving normalized edge correlation $\cos^2(x_i/4)$. If the closing representative reverses a vertex sign, reverse its corresponding leaf reading in the neighboring frame too. Reversing either averaged axis exchanges sum and difference norms without changing their sum.

Strict convexity gives the unique minimizing allocation $x_i=2\arcsin(λ/w_i)$ where $\sum_i\arcsin(λ/w_i)=π/4$. The sum increases from zero to more than $π/4$ as $λ$ rises to $\min_i w_i/\sqrt2$. The resulting positive interior solution has equal weighted marginal costs. For uniform weights each mismatch is $π/(2n)$ and $D=\sqrt2(1-\cos(π/(4n)))/8$.

## Why the calibration error moves in the opposite direction

Under the oscillator preparation assumptions put $b_i=\log p_{i,i+1}$ and $z_i=\log m_i$. Then $b_i=z_i+z_{i+1}$. On odd rings twice $z_i$ is the alternating sum of all $n$ successive products in log coordinates, starting at edge $i$. Put $S=\sum_i 1/w_i$. For perturbations with $\sum_i w_i(δb_i)^2≤1$, Cauchy–Schwarz gives $K=\sqrt S/2$, attained by alternating signs with magnitudes $1/(w_i\sqrt S)$. This is the condition of the unconstrained log inversion. Small multiples give local perturbations at interior points. On even rings the alternating vertex vector is in the kernel.

On $[0,π/2]$ the ratio $(1-\cos(x/2))/x^2$ decreases from $1/8$ to $4(1-1/\sqrt2)/π^2$ since $\sin t/t$ decreases there. The minimum weighted quadratic cost is $π^2/(4S)$ by Cauchy–Schwarz, with $x_i=π/(2Sw_i)$. Bounding the cosine cost above and below by these quadratic costs gives the product inequality. Uniform odd rings approaching infinite size approach the upper constant. For one weight tending to zero with all others bounded away from zero, the quadratic trial allocation puts almost all the angle on that edge. The other costs are quadratic in the small weight, proving sharpness of the lower constant.

| Relative weights | Optimal mismatch in degrees | Win deficit in percentage points | K |
|---|---|---:|---:|
| 1, 1, 1 | 30, 30, 30 | 0.60235 | 1.50 |
| 1, 1, 0.01 | 0.799, 0.799, 88.402 | 0.02533 | 7.16 |
| 1, 1, 0.0001 | 0.008, 0.008, 89.984 | 0.000259 | 70.72 |

The comparison chooses a common weighting convention. Actual uncertainty in the oscillator products also depends on the drift law, denominators and sampling. No common physical dynamics between the experiments is assumed.

## Beyond one ring

For a finite simple graph use the same rule with an independent uniform cue endpoint on each sampled edge. Every odd cycle supplies its own lower bound on the sum of clipped angles. Thus with positive edge probabilities $Q$ is attainable exactly for bipartite graphs. On a cactus graph, where any two simple cycles share at most one vertex, the exact total deficit is the sum of the odd-cycle optima multiplied by their respective total sampling masses. Normalize weights within each cycle first. The bounds add on disjoint edge sets. Attach one cycle or bridge at a time at its shared vertex, rotating the new planar assignment to agree with that center. Each neighboring leaf can be assigned separately in the same plane. This construction makes no claim of additivity when cycles share edges.

The [calculator](square_ring.py) solves one ring. [Tests](test_square_ring.py) compare the optimum with direct Bell-pair scores, check parity and recover the worst calibration perturbations. The proofs are written mathematics.

[Shared edges](SQUARE_THETA.md) extend the lower bound to every vertex of a connected nonbipartite graph, give both constants at the terminals of parallel paths and show where the upper bound fails.
