# Ten fixed ticks suffice at 1/54 turn

Keep the [unknown start, constant sensor offset and adversarial readings](PHASE_WINDOWS.md). Commands here are exact and fixed in advance. The menu can be chosen for this experiment. **Ten ticks are necessary and sufficient at reading error 1/54 turn.** Nine cannot guarantee identification even with an unrestricted menu, since $36/54>1/2$. Any shorter schedule could be extended to nine. The construction changes the available pulses from those used in the 21-tick example.

Choose $0<p\le4/39$ and command zero except for $+p,+p,-p$ at ticks seven, eight and nine. The sharp condition for this particular schedule is

$$\eta<3p/16.$$

At $p=4/39$ the limit is $1/52$ turn. Hence the optimal fixed deadline is ten throughout $1/72\le\eta<1/52$. The upper endpoint is a limit for this schedule. A different fixed schedule achieves the [sharp general bound](PHASE_COVER.md).

## Two overlapping windows

Use the three [weighted residual rows](PHASE_WINDOWS.md#residual-identities). The following are one-based starting ticks. Each target is the sum of the two candidate projections modulo one.

| Pair | Window starts | Targets | Combine |
|---|---|---|---|
| A,B | 1 and 2 | $-3p,-3p$ | Add |
| A,C | 1 and 2 | $-3p,+3p$ | Subtract |
| B,C | 2 and 3 | $+3p,-3p$ | Subtract |

The B,C row takes only eight readings. For either side of each pair the absolute sum of the individual reading coefficients is at most 18. Discard candidates outside their individual error bounds. A surviving pair's two centered projections in each window must sum to the listed real target because

$$36\eta + 3p < (36\cdot3/16+3)p \le 1.$$

Each true projection itself has magnitude below half a turn. Combining the windows before summing the absolute coefficients leaves a norm of 16 for **each** rule in each pair. To check the arithmetic, convolve each weight row with the candidate's four negated coefficients followed by one, then add or subtract its one-position shift. The [decoder](phase_ten.py) rejects any candidate whose combined magnitude exceeds $16\eta$. If two survived, $6p\le32\eta$, a contradiction. A true rule survives even with correlated errors, since the same physical reading appears in both windows.

## A collision exactly at the boundary

Multiply each integer below by $p/16$ turns. Use zero offset in both explanations.

| Quantity | Values |
|---|---|
| Initial word A | −32, 20, −8, 8 |
| Initial word B | −338, 146, −74, 26 |
| Command | 0, 0, 0, 0, 0, 0, 16, 16, −16, 0 |
| Reading errors A | −3, −3, −3, −3, 3, 3, 3, 3, 3, −3 |
| Reading errors B | Opposite of A |
| Common measured word | −15, 5, −7, −3, −5, −1, 3, 7, −21, −27 |

The integer updates coincide after the indicated errors, even before reduction modulo one. Therefore ambiguity at the endpoint persists for any larger allowance. [Tests](test_phase_ten.py) replay this witness at three amplitudes and exercise every corner of the ten-dimensional error box at $\eta=1/54$ for one start and offset per rule. The inequalities above handle the full error box and arbitrary starts.

[PhaseTen](PhaseTen.lean) replays the two integer histories in the Lean kernel. Scaling, the error bounds and optimal deadline argument are analytical.

[The full ten-tick optimization](PHASE_COVER.md) resolves the remaining question for arbitrary fixed commands. Its sharp threshold is 2/99 turn.
