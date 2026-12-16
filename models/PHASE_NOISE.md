# How much noise can the four-tick lag tolerate?

Keep the [delayed experiment](PHASE_DELAY.md) with arbitrary initial phases, an unknown constant readout offset, and a deterministic controller. At tick $t$ it sees readings through $t-4$. The referee sees all eight readings and the commanded pulses. Each reading has additional circular error at most $\eta$ turns and every delivered pulse, including a commanded zero, can differ from its command by at most $\delta$ turns. Errors may vary adversarially at each tick. The offsets, starts and errors can differ across competing explanations.

Let $P$ be a finite menu of turns containing zero. Plot $6p$ modulo one for every $p\in P$. Let $G$ be the largest circular gap, taking $G=1$ for a single distinct point. Put $\rho=(1-G)/2$. **Guaranteed identification by tick eight is possible exactly when**

$$54\eta+21\delta<\rho.$$

| Commands | Sixfold phases | Radius | Reading error limit with exact pulses |
|---|---|---:|---:|
| 0 or 1/2 | 0 | 0 | Impossible even at zero error |
| 0 or 1/4 | 0, 1/2 | 1/4 | Strictly below 1/216 |
| 0, 1/9 or 2/9 | 0, 1/3, 2/3 | 1/3 | Strictly below 1/162 |

For $N$ equally spaced commands, $K=N/\gcd(N,6)$ and $\rho=(K-1)/(2K)$. Among all menus of size $m$, the largest possible radius is $(m-1)/(2m)$ because some gap is at least $1/m$. The commands $j/(6m)$ for $0\le j<m$ attain it. Even with unlimited menu refinement, a reading error of 1/108 turn precludes this eight-tick guarantee. The bound concerns a specific observation protocol and deadline.

## Separate the candidates

Use the [implementation](phase_noise.py) with all commands zero except $p_6$. Choose it to maximize the circular magnitude of $Z=3(y_1-y_2+p_5)-6p_6$, using the readings $y_1,y_2$ available then. This maximum is at least $\rho$. Indeed the smallest radius of an arc covering the sixfold menu is half the complement of the largest gap.

For rule $D$ define the vector $R_D$ with entries $y_t-D\cdot(y_{t-4},\ldots,y_{t-1})-p_t$ for $t=5,\ldots,8$. For each row below form the sum of the two indicated dot products.

| Pair | Left weights | Right weights | Sum | Bound if both fit |
|---|---|---|---|---|
| A, B | (−4,5,−3,2) | (1,1,3,−2) | $Z$ | $54\eta+21\delta$ |
| A, C | (−3,4,0,−1) | (0,2,−3,1) | $Z+3p_7$ | $34\eta+14\delta$ |
| B, C | (1,5,2,0) | (−4,1,−2,0) | $Z$ | $48\eta+15\delta$ |

[PhaseNoise](PhaseNoise.lean) proves all three identities in any additive commutative group. To bound one term, expand the weighted residual in the eight reading errors **before** summing absolute coefficients. For A the weights sum to zero, eliminating its constant offset term. B and C preserve constant words. Each command error has the weight of its residual. For example the A and B reading coefficients in the first row are $(4,-1,2,0,-8,6,-5,2)$ and $(-1,-2,-2,0,8,-6,5,-2)$, with absolute sums 28 and 26. The command weights have absolute sums 14 and 7.

Discard a candidate if any of its weighted residuals exceeds its individual allowance. The true rule survives. Since $p_7=0$, the table and the strict bound exclude every pair.

## Construct a collision at equality

Take **any** policy. Fix $y_1$ and thereby $p_5$. Choose $y_2$ so that $3(y_1-y_2+p_5)$ is a center of a shortest covering arc. Whatever $p_6$ the policy selects, $\|Z\|\le\rho$. Suppose the error budget is at least $\rho$.

Choose reading and command errors separately for A and B so the first weighted sum of their error contributions equals $Z$. Concretely multiply each allowed error by the sign of its coefficient and by the centered representative of $Z$ divided by $54\eta+21\delta$. For a zero budget use zero errors. Use no command errors through tick four. Write $u_i,v_i$ for the resulting residual errors for A and B at ticks $5,\ldots,8$, indexed by $i=1,\ldots,4$. These exclude the constant offset. Put $d_i=v_i-u_i$.

With $a=3y_1$, $b=3y_2$, $p=3p_5$ and $q=3p_6$, set

$$m=b+q+d_1-2d_2+d_3-d_4+3v_2.$$

Choose $3y_3=m+d_1$ and $3y_4=m+d_2$. This fixes $p_7,p_8$ without revising any earlier command. Generate $y_5,\ldots,y_8$ by B using the commands plus residual errors $v_i$. The first weighted identity for the chosen errors implies $3y_5=m+d_3$ and $3y_6=m+d_4$ by substitution. [PhaseNoiseWitness](PhaseNoiseWitness.lean) verifies that substitution and the offset identity.

At each scored step $R_B=R_A+3y_{t-2}$, so $R_A=-m+u_i$. Use sensor offset zero for B and any offset with triple $m$ for A. Subtract each explanation's reading errors and offset from the first four readings and invert its four shifts. These starts generate the identical eight readings under the same feedback policy. Hence no decoder can guarantee a correct answer at equality or above.

[Exact replay tests](test_phase_noise.py) drive both systems from the reconstructed starts under multiple policies, including menus with irregular spacing. They also test the decoder below threshold. The overall minimax proof is analytical. Lean checks the algebraic identities, leaving circular geometry, the error bounds and the policy quantifiers outside those lemmas.

[Longer experiments](PHASE_WINDOWS.md) give the sharp nine-tick fixed-schedule threshold, a 21-tick improvement and a regime in which all future commands can be cancelled.
