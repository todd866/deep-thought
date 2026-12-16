# When nine pulse values give less control than eight

Replace the [exact incoming pulses](PHASE_CHOICE.md) by the equally spaced menu $H_N=\{0,1/N,\ldots,(N-1)/N\}$ in turns. The clock has width $k$, zero dynamical offset, free update $A$ and error word $Qx=(k-1)(A^k-I)x$. Measure error by the largest distance of any coordinate of $Qx$ to zero on the circle. During feedback $Qx$ always denotes the error predicted from the current state **if left unforced**. A moving sum spanning pulses needs their known contributions subtracted.

| Width four | Distinct error corrections after four pulses | Optimal worst error at a deadline |
|---:|---:|---:|
| 3 levels | 1 | 1/2 |
| 6 levels | 16 | 1/4 |
| 7 levels | 2,401 | 1/14 |
| 8 levels | 4,096 | 1/16 |
| 9 levels | 27 | 1/3 |
| 10 levels | 10,000 | 1/20 |
| 12 levels | 256 | 1/8 |

Switching from eighths to ninths replaces the old actions. A menu retaining every previous action cannot worsen the optimum. Three levels can move the physical state while leaving every error coordinate unchanged.

## Exact reachability at any deadline of at least k steps

Write $m=k-1$, $d=\gcd(m,N)$, $R=N/d$, and $g=\gcd(m,R)$. The reachable error corrections form the subgroup

$$\left\{z/R:\ z\in(\mathbb Z/R)^k,\quad \sum_{i=0}^{k-1}(i+2-k)z_i=0\bmod g\right\}.$$

It has $R^k/g$ points. The last coefficient is one. Extra waiting cannot enlarge the subgroup.

To see this, an arbitrary pulse history adds a physical displacement in $H_N^k$ since $A$ is integral. In the last $k$ steps one may prescribe any incoming displacement word. Subtract the sum of the earlier incoming displacements from each desired entry to obtain the pulse. Thus the full error image is $Q(H_N^k)$, even allowing adaptive feedback.

Put $B=A^k-I$. On integer grid numerators the map reduces to $(m/d)B$ modulo $R$. The scalar is a unit. To solve $Bv=\delta$ modulo $R$, set $S=\sum_i v_i$. The running sum before step $i$ is $S+\sum_{j<i}\delta_j$, so necessarily

$$v_i=S+\sum_{j<i}\delta_j-\delta_i,\qquad
mS=\sum_i(i+2-k)\delta_i.$$

Conversely any solution for $S$ gives such a word by substitution. The scalar congruence is solvable exactly when the right side is divisible by $g$. Multiplication by the unit does not affect this test. Any lift of the resulting word from modulo $R$ to modulo $N$ works.

## Optimal finite sensor at a checkpoint

When $g=1$ the covering radius is $1/(2R)$ by rounding to the nearest grid point, with equality at a midpoint. Otherwise the radius is $1/R$. A missing grid point is at least that far from every allowed grid point, and any desired error word can occur since $Q$ is onto. For the upper bound round every desired correction down. If its congruence fails, round one entry up. The coefficients include a representative of every residue modulo $g$, so one increment always suffices. All coordinates then miss by at most one grid spacing.

[The controller](phase_grid.py) takes $k$ sensor symbols with $R$ possible values each. The instrument quantizes the negative predicted free error at the deadline, $-A^k Qx$, before the finite decoder picks any pulses. This assumes that linear combination can be measured before rounding. It does not assume raw rounded phases can be used interchangeably. Measuring afresh at each block start repeats the guarantee every $k$ ticks.

## Between checkpoints

Width four with eight levels provides a counterexample. Starting at $(1/5,0,0,0)$, the block controller has error $1/20$ at ticks 4, 8 and 12, yet the error is $1/2$ at tick 11.

There is also a policy-independent obstruction. Suppose $R\ge2$ and put $c=1/((k+1)R)$. At any fixed deadline choose a start whose free error there equals $(c,\ldots,c)$. Every attainable coordinate differs from $c$ by a multiple of $1/R$. For a uniform bound strictly below $kc$, only $c$ itself is available. The next free error is $(c,\ldots,c,kc)$. A pulse $p$ adds $Q(0,\ldots,0,p)$, with first coordinate $mp$. To keep the first error below $kc$ this must vanish modulo one. Then every error correction vanishes and the last entry is $kc$. Thus **no policy** can guarantee a smaller bound at two adjacent deadlines for every start. At width four and eight levels this lower bound is $1/10$. It need not be the optimal all-tick radius.

## Following a prescribed alphabet

An alternative calibrated sensor reads $m\sum_i x_i$ rounded to the nearest $R$-grid value before every pulse. Choose $p\in H_N$ that cancels this rounded value after multiplication by $m$. Every incoming entry lies within $1/(2mR)$ of an alphabet phase in $H_m$. After $k$ ticks that bound holds for every entry at every subsequent tick. This distance to the alphabet is sharp. At any fixed deadline the free state can be arbitrary and the physical displacement lies in $H_N^k$. The combined one-coordinate grid $H_N+H_m$ has spacing $1/(mR)$.

This sensor uses an absolute phase reference. It measures a different target from the error-only controller. At width four and eight levels the all-tick alphabet bound is $1/48$ turn. Nearness to the alphabet does not ensure the same symbolic sequence as one autonomous orbit.

For comparison the calibrated rule also gives a sufficient all-tick error bound of $m2^{k-1}/(2R)$. The rows of $B$ are nonnegative. The row sums of $A^k$ start at $k$ and evolve by $s_{i+1}=2s_i-1$ through row $k-1$, hence those of $B$ are $m2^i$. Apply $B$ to centered representatives of $mx$. At width four, 193 levels suffice for a bound below $1/16$ by this estimate. No minimality is claimed.

[Exact tests](test_phase_grid.py) enumerate pulse images directly, check the finite decoder, exercise sharp lower-bound inputs and compare checkpoint and continuous operation. The general reachability and optimality proofs are analytical. These statements concern a noiseless controlled model.

## The cost of keeping one sequence

Require the entire register to stay close to one free orbit on $H_m^k$ from tick $k$ onward. Even if the controller may choose the orbit after seeing the entire history, the sharp worst-case radius is $1/(2N)$. At width four with eight levels this triples the alphabet radius, from $1/48$ to $1/16$ turn. The ratio in general is $m/d$.

For the upper bound pick any reference orbit $y$. At each tick round the predicted incoming difference $\sum_i(x_i-y_i)$ to the nearest multiple of $1/N$ and apply its negative. This uses one of $N$ sensor symbols each tick with a known reference. Each new coordinate meets the bound immediately and the initial word clears in $k$ ticks.

For necessity, multiplication by $N$ erases the entire pulse history. At tick $t$ the first coordinate of $Nx_t$ equals that of $NA^t x_0$ modulo one. For a uniform initial word on the torus these readings are pairwise independent and uniform. Indeed $A$ is invertible over the integers by the reverse update. After shifting to the earlier time, the later first coordinate contains a nonzero integer coefficient of some other coordinate. Before $k$ shifts it is another coordinate, and from $k$ onward all coefficients are positive by the sum recurrence. Conditional on the first phase, multiplying an independent uniform phase by a nonzero integer and adding a fixed phase preserves uniformity.

Fix one candidate orbit and radius $0\le b<1/(2N)$. At any tick the scaled first coordinate must fall within $Nb$ of the scaled target. The hit probability is $p=2Nb$. Over $L$ ticks the hit count has mean $Lp$ and variance $Lp(1-p)$ by pairwise independence. Chebyshev bounds the probability of all hits by $p/(L(1-p))$. Even allowing any of the $m^k$ references, the union bound tends to zero. This excludes smaller radii for almost every initial word, even with advance knowledge and arbitrary memory. The same argument covers any fixed finite library of trajectories.

A rational witness avoids sampling. Start at $(1/101,0,0,0)$ with eight levels. At ticks 4 through 12 discard each candidate whose scaled word misses the free scaled word by more than $1/3$ turn in any coordinate. The exact survivor counts are **16, 11, 8, 5, 4, 3, 2, 1, 0**. No pulse policy can follow one of the 81 references within $1/24$ throughout those ticks. A test scoring only distance to the alphabet can pass every tick while missing this failure. The finite witness and tracking rule are checked in Python. The infinite-horizon lower bound is analytical.

## The earliest impossible phrase

For width four, eight equally spaced actions and tolerance $1/24$, **tick 9 is the earliest deadline at which some start defeats every plan**. Score the full register on every tick from 4 through the deadline. Give the planner the exact start, the deadline and free choice of one reference orbit on thirds. This measures what any controller could achieve from that start. A referee watching one particular player may see an avoidable mistake sooner.

Write $u_i$ for the free incoming phase at update $i$ and $v_i$ for the reference incoming phase. For a fixed reference the exact optimal cost through deadline $T\ge4$ is

$$\frac18\max_{1\le i\le T}\|8(u_i-v_i)\|_{\mathbb R/\mathbb Z}.$$

Each of these incoming entries appears in a scored register. Scaling by eight erases every pulse, giving a lower bound. At insertion the earlier pulses have displaced the predicted sum by a multiple of an eighth. The next action can therefore choose any lift independently, including the nearest one. The shift preserves that error until the entry leaves the register. This proves simultaneous attainment.

The scaled reference $8v_i$ still ranges over thirds since multiplication by eight permutes them. Its first four values can be chosen freely by invertibility of the shift. For each $i$ the allowed distance $8/24$ excludes at most one ternary symbol. If none are excluded, forbid one arbitrarily to make the problem harder. Subtract the ternary trajectory beginning with the first four forbidden values from both candidates and forbidden values. Linearity preserves the recurrence and the comparison. The first four forbidden symbols are now zero.

[Exhaustion](phase_phrase.py) checks the 16 remaining starts against all $3^4=81$ possible forbidden tails through tick 8. Every tail has a survivor. At tick 9 an abstract obstruction could be an artifact of allowing arbitrary tails, so the last two columns use the actual start $(3,1,7,56)/64$. Its scaled incoming stream in eighths is $(3,3,5,3,6,1,7,1,7)$.

| Deadline | Minimum survivors for arbitrary exclusions | Witness survivors | Witness optimal error in units of 1/192 turn |
|---:|---:|---:|---:|
| 4 | 16 | 16 | 1 |
| 5 | 10 | 11 | 2 |
| 6 | 4 | 6 | 3 |
| 7 | 2 | 3 | 5 |
| 8 | 1 | 1 | 7 |
| 9 | 0 | 0 | 9 |

[Tests](test_phase_phrase.py) replay optimal pulses for every row and compare the formula with every pulse sequence in two smaller games. Here a plan means one free reference trajectory. The controller itself can use a consistent feedback policy even when its output cannot fit any such trajectory.

## A seven-sphere of compatible timing constraints

Use a different start, $(1,13,13,140)/160$. Keep the same eight commands, four phases, 81 references and sum rule. Label the nine **incoming entries** by $1,\ldots,9$. Each label asks for agreement with the corresponding entry of the same reference to within $b$ turns. Dropping a label waives that entry wherever it appears in a scored register. Dropping just one snapshot could leave the same entry visible in another snapshot.

Let $C_i(b)$ be the set of reference seeds for which the controller can satisfy label $i$. The independent choice of lift above makes membership in an intersection equivalent to meeting all those labels with one pulse sequence. The nerve has a face for each set of labels whose intersection is nonempty. The planner can choose a different seed and pulse sequence for different faces.

The free scaled incoming numerators modulo 20 are $(7,13,13,13,6,5,17,1,9)$. For each ternary reference stream with scaled symbols $a_i$ and each free numerator $w_i$, take the shorter residue of $3w_i-20a_i$ modulo 60 in absolute value. This gives the optimal error in units of $1/480$ turn. The [exact census](test_phase_phrase.py) replays all 81 profiles by minimizing over the eight physical actions at each insertion.

| Labels retained | Best maximum error in units of 1/480 | Feasible seeds at 20/480 |
|---|---:|---:|
| All nine | 21 | 0 |
| Omit 3 or 7 | 19 | 3 each |
| Omit 1, 2, 4, 5, 6 or 8 | 19 | 1 each |
| Omit 9 | 17 | 1 |

Thus for $19/480\le b<21/480$ all 511 proper subsets, including the empty set, are feasible. The only absent face is the full set. This is precisely the boundary of an eight-simplex, whose geometric realization is $S^7$. Its top reduced homology over the integers is generated by the oriented boundary. Below the interval at least one facet is missing, so no nonzero top cycle can remain. At the upper endpoint the full simplex fills it. This gives an exact lifetime for the seven-dimensional class under relaxation of the tolerance.

The sphere describes **which demands can be met together**. The phase state still lives on a four-torus. The finite sets of eligible seeds can have disconnected intersections, so one cannot infer a sphere in the space of seeds from this nerve. No physical extra dimensions or quantum advantage follow. The obstruction is classical and persists even when the planner knows the whole future.

[Uniform-start census](PHASE_VOLUME.md) quantifies the seven-sphere, the other obstruction with the same late score, and the first perturbation that removes this example.

[PhasePhrase](PhasePhrase.lean) checks both finite searches in the earliest-deadline argument in the Lean kernel. Every normalized four-entry forbidden tail has a survivor, and none of the 81 scaled ternary orbits fits the specified nine-entry stream in eighths. The reduction from real phases to those searches is analytical.
