# When more readings change what can be inferred

Use the [same adversarial observation model](PHASE_NOISE.md), now with predetermined commands. The four initial phases and constant readout offset are unknown. Each sensor error is at most $\eta$ and each command error at most $\delta$ turn. We measure error on the circle. No independence, zero mean or sampling distribution is assumed.

## Nine ticks

For a finite menu containing zero put $L=\max_p\|3p\|$. A fixed nine-tick experiment guarantees identification **exactly when**

$$36\eta+11\delta<L.$$

Use a maximizing pulse at seven and eight and zero elsewhere. For a half-turn option, $L=1/2$. With exact pulses the reading error must be strictly below $1/72$ turn. The [lag-four eight-tick test](PHASE_NOISE.md) cannot use the menu of zero and a half turn to guarantee identification even without errors. These deadlines have different control assumptions. The nine-tick converse below is for predetermined schedules.

### Residual identities

Use residuals $R_D$ as in the eight-tick argument, beginning at tick five. Sum the left and right weighted residuals. The B,C row uses only four residuals. The last two columns are the total absolute reading and command error coefficients after collecting terms separately in the two candidate explanations.

| Pair | Left | Right | Sum modulo one | Reading | Pulse |
|---|---|---|---|---:|---:|
| A,B | −1,−1,2,−1,1 | 1,1,1,1,−1 | $-3p_7$ | 28 | 11 |
| A,C | −1,−1,−1,2,1 | 1,1,1,1,−1 | $-3p_8$ | 36 | 11 |
| B,C | −1,−2,−3,−1 | 1,2,0,1 | $3p_7$ | 32 | 11 |

These identities follow by expanding each residual. The A weights sum to zero, removing the unknown offset. B and C preserve constant words. Each candidate must satisfy its individual error bounds. The triangle inequality then excludes all three pairs under the strict condition.

### A common record when the bound fails

Fix any nine commands. If $\|3p_8\|\le36\eta+11\delta$, select sensor and actuator errors under A and C making their combined weighted residual errors equal $-3p_8$ modulo one. This is possible because each bounded real error independently supplies an interval and their weighted intervals sum to the full stated range. Use zero command errors before tick five. Let $u_t,v_t$ be these individual unweighted residual errors for A and C. Use zero offset for both.

Choose $3y_{t-1}=v_t-u_t$ for $t=5,\ldots,9$. This gives readings four through eight up to thirds. Since $R_C-R_A=3y_{t-1}$, the two residual defects $R_A-u$ and $R_C-v$ agree. At tick eight the C residual has coefficient $-1$ on $y_4$. The defect there is killed by three. To see this, add the two weight rows for A,C. The sum is zero except for a three at tick eight, and their weighted defect sum vanishes. Adjust $y_4$ by the defect to meet the equation exactly without changing its triple. Solve backward for $y_3,y_2,y_1$ with the C equations at seven, six and five, then forward for $y_9$. Both rules now fit exactly after accounting for their errors. Subtract their respective reading errors and invert the first four updates to recover the two starts. [The constructor](phase_windows.py) produces the common record and both histories.

## Twenty-one ticks can beat every fixed nine-tick schedule

Choose $p=1/18$, $\delta=0$, $\eta=1/54$. Command $p$ on ticks 7 through 20 and zero elsewhere. Apply each row to thirteen overlapping windows starting at ticks 1 through 13. Their signed targets have size $13/6$ turns after addition in the reals. The total reading error bounds are $64/54$, $108/54$ and $112/54$ turns, all smaller. This exceeds the error tolerance possible in nine fixed ticks even with unrestricted choice of the menu.

Why can circular readings be added this way? For each candidate take the centered real representative of its weighted residual in each window. The candidate's individual error bound is below half a turn, so a true candidate's representative equals the actual weighted error. If both candidates survive, their two representatives sum to the target modulo one. Their combined bound plus the target magnitude is strictly below one, forcing equality in the reals. Thus the decoder can sum these representatives without losing a whole turn. It must combine coefficients of the same physical error across windows before taking absolute values. Cancellation here is deterministic.

## A sharp unlimited-time threshold for pulse error alone

For the symmetric menu $\{0,p,-p\}$ with $0<p\le1/14$ and exact readings, some finite experiment guarantees identification if and only if $\delta<p$. If $\delta\ge p$, the adversary can cancel every pulse. From zero all three rules then give the same record forever, including under adaptive control.

For the other direction use $m\ge8$ windows. Apply $p$ on ticks 7 through $m+7$, then alternate $p,-p$ for $m$ more ticks starting at $m+8$. Use the first $m$ windows for A,B and A,C. For B,C start the windows at ticks $m+2$ through $2m+1$ and alternate the signs in the sum. Finish at tick $2m+8$. Each pair's target magnitude is $3mp$.

| Pair | Combined reading coefficient norm | Combined pulse coefficient norm |
|---|---:|---:|
| A,B | 64 | $3m+10$ |
| A,C | 108 | $3m+16$ |
| B,C alternating | $8m+12$ | $3m+6$ |
| B,C constant, for the shorter experiment | 112 | $11m$ |

For a row of weights $w$ and rule $D$, the pulse coefficients are $w$. The reading coefficients are its convolution with $(-D_1,-D_2,-D_3,-D_4,1)$. Convolve each again with the length-$m$ constant or alternating sign word. For a coefficient list of length $h\le m+1$, the two edges are its signed prefix and suffix sums of lengths 1 through $h-1$, with $m-h+1$ interior copies of the full signed sum, up to sign. Adding absolute values for both rules gives the table.

When $\delta<p$, $11\delta+3p<1$ and $7\delta<1/2$, justifying the same real lift of the residuals. Choose $m$ large enough that $(3m+16)\delta<3mp$. Every candidate pair is excluded. For instance $p=1/14,\delta=1/16,m=40$ works. With both errors present, [the implementation](phase_windows.py) checks sufficient bounds for a chosen schedule. No sharp joint infinite-time threshold is claimed.

[Tests](test_phase_windows.py) replay common histories, verify coefficient sums and exercise the longer schedules with errors of both signs. The horizon arguments and bounds are analytical.

[Ten fixed ticks](PHASE_TEN.md) are sufficient and necessary at 1/54 turn if the menu can change. The shorter schedule uses both pulse signs.

[PhaseNine](PhaseNine.lean) verifies the three weighted residual identities in an additive commutative group. The lifting and error arguments remain analytical.
