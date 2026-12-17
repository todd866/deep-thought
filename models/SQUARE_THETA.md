# When odd loops share edges

Use the [weighted cue game and log-product calibration](SQUARE_RING.md) on a finite connected simple graph with positive edge weights summing to one. Let $D$ be the optimal game deficit from the ideal score. For a vertex $r$ define its calibration sensitivity by

$$
K_r^2=\sup_{z\ne0} \frac{z_r^2}{\sum_{ij} w_{ij}(z_i+z_j)^2}.
$$

Here $z$ represents a change in vertex log means. On a graph with an odd cycle the denominator is positive for every nonzero change, since signs alternating around an odd cycle force zero and connectedness propagates it. The definition uses compatible log-product perturbations. It also equals the squared norm of the weighted least-squares reconstruction at $r$ for arbitrary data errors, since orthogonal projection onto compatible edge changes cannot increase their weighted norm.

**The lower bound survives all overlaps.** For every vertex of every such graph,

$$
D K_r^2 ≥ \frac{\sqrt2}{32}(1-1/\sqrt2).
$$

The ring upper bound fails in general. It does survive at either terminal of any number of internally disjoint paths between two terminals. This includes two triangles sharing an edge.

## Two copies of each vertex

Fix the cue frames before play as in the [edge argument](SQUARE_SWAP.md). Build a graph with two vertices $i^+,i^-$ per original vertex. Each edge joins opposite signs in both directions, with length equal to its clipped rounded-frame distance $x_{ij}∈[0,π/2]$. An odd cycle and connectedness ensure all lifted vertices communicate. Zero lengths are allowed.

Every walk between $r^+$ and $r^-$ projects to an odd closed walk. Its frame transport is a signed component swap, so its length is at least $π/2$. Repeated vertices cause no difficulty because each incidence uses the same rounded frame up to signs. With $d$ the shortest-path distance set

$$
z_i=(d(i^+,r^-)-d(i^+,r^+))/2.
$$

Sign reversal negates this function, and each distance is 1-Lipschitz. Thus $z_r≥π/4$ and $|z_i+z_j|≤x_{ij}$. Consequently $K_r^2\sum w_{ij}x_{ij}^2≥π^2/16$. The edge deficit is at least $\sqrt2(1-\cos(x_{ij}/2))/8$. Use the ring's quadratic lower estimate and average. The resulting bound holds for each fixed frame assignment and therefore for randomized strategies too.

## A weak bridge breaks the other direction

Give a triangle three unit weights and attach a fourth vertex by a single edge of weight $ε$, then normalize by $3+ε$. The bridge can always be played ideally by putting the new center perpendicular to its neighbor, so $D$ is the uniform triangle deficit times $3/(3+ε)$. A change supported only on the new vertex gives $K_4^2≥(3+ε)/ε$. Their product diverges as $ε$ tends to zero. Local calibration can fail badly even when a well-sampled loop elsewhere still imposes a coordination cost.

## Exact solution for parallel paths

Suppose the whole graph consists of internally disjoint paths between terminals A and B. Include both odd and even lengths, counted in edges. Otherwise the graph is bipartite. Write $L=π/2$. Each odd path together with each even path makes an odd loop. The minimum total clipped distance on an even path plus the minimum on an odd path must therefore be at least $L$. Reducing angles as needed, we can set all even path totals to $t$ and all odd totals to $L-t$ for some $0≤t≤L$.

Conversely those totals are attainable. Start each path at angle zero. On even paths advance by $π/2+x_e$ per edge, and on odd paths by $π/2-x_e$. Both arrive at the same line $t$ modulo $π$. Choose the [ring leaves](SQUARE_RING.md#the-game-and-its-exact-optimum) with the corresponding signed deviation, correcting endpoint signs to the chosen line representatives. All paths fit one plane, since the only shared center constraints are at the terminals. Alice can optimize separately for every edge.

For path $p$ and total $s$, minimize $\sum_{e∈p} w_e(1-\cos(x_e/2))$ by setting $x_e=2\arcsin(λ_p/w_e)$ with sum $s$. Its marginal cost is $λ_p/2$. Thus minimize the total by equating the sum of the even multipliers to the sum of the odd multipliers. The first sum increases strictly with $t$, the second decreases, giving one solution. Multiply the resulting total by $\sqrt2/8$ for $D$.

For equal edge weights on two triangles sharing a side, the one-edge path carries 45.4512° and the two two-edge paths each carry 44.5488°, divided equally between their edges. The win deficit is 0.54081 percentage points. Counting the two triangles separately would use the shared link twice.

## Calibration uses the same path split

Let $S_p=\sum_{e∈p}1/w_e$ and $C_j=\sum_{p\text{ of parity }j}1/S_p$, with $j=0$ for even. The alternating sum of edge log changes along a path is $z_A-z_B$ on even paths and $z_A+z_B$ on odd paths. For fixed terminal changes the minimum energy is

$$
C_0(z_A-z_B)^2+C_1(z_A+z_B)^2 .
$$

Cauchy–Schwarz gives this minimum on each path by alternating edge changes proportional to inverse weights. They determine the internal changes recursively, and the alternating sum guarantees the required final value. Consequently $K_A^2=K_B^2=(1/C_0+1/C_1)/4$.

The minimum of the quadratic angular cost is the minimum of $C_0t^2+C_1(L-t)^2$, namely $L^2/(1/C_0+1/C_1)$. The two quadratic comparisons from the ring proof now give both ring constants at either terminal. For the equal-weight shared triangles $K_A^2=K_B^2=5/2$.

The [calculator](square_theta.py) solves the two-terminal game numerically and computes calibration sensitivity with rational arithmetic. [Tests](test_square_theta.py) independently invert the weighted signless Laplacian, contract the realized edge axes, recover single rings and check the weak bridge. The general graph argument assumes the same weighting convention as the ring comparison.

[Lean](SquareLogWalk.lean) checks telescoping along arbitrary paths, both closure signs, recovery from paths of opposite parity, the scalar quadratic budget, the local distance estimate and the final inequality conditional on the lift and cost bounds. The construction of the graph cover and the game reduction remain written arguments.

[Complete graphs](SQUARE_CLIQUE.md) show that even equal weights and vertex symmetry do not give a uniform upper bound on the product.
