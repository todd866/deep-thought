# How much of an answer has to enter the record?

In the [two-setting experiment](SQUARE_REPLIES.md), keep the phase setting, row and column. For rows 1 and 2 store just one answer bit after play. **Did Alice's sign at the requested column equal Bob's middle sign?** Use zero-based indices throughout. On row 1 this records a win. On row 2 it asks a different question. Row 0 provides no information about the overlaps. No message passes between players.

This recovers all six complex overlaps from repeated trials with the same two product rotations. It uses both informative rows. If only row 1 were available, one fixed binary statistic per column and setting would give only six real probabilities for twelve unknowns.

## Why one bit works

At a fixed setting and column let $L,R$ denote the real parts of the two adjusted overlaps in the [edge table](SQUARE_REPLIES.md). Put $C=(L+R)/2$ and $D=(R-L)/2$. Write $U=A_j B_1$ and $V=A_j B_2$. For each legal pair of answer triples the probability is

$$
\begin{aligned}
P_1(a,b)&=(1+UC+VD)/16,\\
P_2(a,b)&=(1+UD+VC)/16.
\end{aligned}
$$

To see this, expand the two outcome projectors. Only entries with matching flips on the two sides contribute. The identity contributes one. Alice's relevant flip has positive signs on both edges in row 1 and signs $-,+$ in row 2. Bob's two corresponding flips have those same respective patterns. Other terms vanish. Each sign pair occurs four times.

The two conditional means of $U$ are therefore $C,D$. Subtract and add to get $L,R$, then use the second phase setting to obtain imaginary parts. Ordinary win records retain $U$ on row 1 and $V$ on row 2, measuring $C$ twice. For the hidden Bell pair from the earlier example the unrotated mask-one overlaps are $+1,-1$. The new bit is always zero on row 2, column 1, while a complete copy gives a fair bit there.

## What does the shorter record cost?

At the complete copy $C=D=0$, quantify local precision by Fisher information for $(C,D)$ per trial in one column and setting. Use equal numbers of the two rows. Permit any fixed, possibly randomised compression after the answers, depending on the row. Compare the smallest eigenvalue, which measures the least information in any unit direction. These are local statements for single-trial codes. They do not price the question labels, joint coding across trials or the storage of aggregate counts.

| Answer symbols available | Best least information | Attaining rule |
|---|---:|---|
| 1 | 0 | Discard the answers |
| 2 | 1/2 | Keep $U$ |
| 3 | 3/4 | Keep $U$ and retain $V$ only when $U=+1$ |
| 4 or more | 1 | Keep $(U,V)$ |

At the centre the gradient of log probability is a uniform square corner $S=(U,V)$ on row 1 and $S=(V,U)$ on row 2. Full information is the identity. For recorded symbol $Z$, differentiating the sum over answers gives score $E[S\mid Z]$. Thus the information matrix is the second moment of that conditional mean. Its trace equals two minus the mean squared error of approximating the corner by its conditional mean.

For two symbols the centred conditional means span at most one direction on each row. Total variance bounds every eigenvalue by one, so the trace is at most one. For three symbols, fixing any three reconstruction points and assigning each corner to its nearest point can only decrease error, even if the original code split identical corners. Two corners must then share a point. Their squared distances to that point sum to at least half their squared separation, hence at least two. Averaging over four corners gives error at least $1/2$ and trace at most $3/2$. The smaller eigenvalue of the row average is bounded by half its trace. The listed binary and ternary rules give row-1 diagonal entries $(1,0)$ and $(1,1/2)$ respectively. Row 2 exchanges the entries, attaining both bounds.

Four symbols also retain the entire statistical information away from the centre. Given $(U,V)$ the four original answer pairs are equiprobable regardless of the preparation. Near the centre any two distinct corners have different likelihood ratios as the overlaps vary, so merging any two loses some information. This distinguishes identifying the state from retaining the precision of full observations.

[Decoder](square_bit.py) and [tests](test_square_bit.py) check all twelve real coordinates against the game projectors, all binary splits up to identical corners, and all ternary assignments of the four corners. The information bounds are written proofs.

[Away from the complete copy](SQUARE_FLOOR.md), the middle-sign bit can lose almost all relative precision in one direction. A four-step cycle gives a sharp uniform guarantee.
