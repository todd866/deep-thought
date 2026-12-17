# What disappears when the referee keeps only the score?

Use the [phase scan](SQUARE_SCAN.md) with trusted devices and the same four-branch preparation. Restrict the added phase controls on Alice's two qubits to separate rotations. No operation during a round connects the players.

**Even infinitely many such settings can miss a surviving Bell pair if the referee keeps only the win probability for each question pair. Two settings suffice with the answers already produced during play.**

## A complete copy and a surviving resource

Compare four mutually orthogonal tags with $(a,a,b,-b)$ for orthogonal unit vectors $a,b$. The first preparation leaves the players a classical mixture. In the second, reading the first bit locally gives them matching bits. When it is one, Alice changes the sign of the second bit's one state. The second pair is now a Bell pair in either case, permitting [better than classical play](REPLAN.md).

In computational order use phases $(1,v,u,uv)$ for unit complex $u,v$. Both edges 01 and 23 acquire the same multiplier $v$. Their overlaps in the second preparation are $+1,-1$, so they cancel in every cell score. All other off-diagonal entries vanish. Thus all nine scores match the complete copy for every product phase. This statement concerns the fixed measurement plan, even when the phase choice depends on previous scores. Fresh preparations are assumed.

More generally the two edges of mask one appear only through their complex sum under product phases. One extra nonproduct setting supplies only one real constraint on their complex difference. Near the identity Gram matrix a small invisible perturbation always remains. Thus at least two nonproduct settings are necessary for unrestricted reconstruction from cell scores. Settings 1 and 2 of the four-setting scan attain that count. Their extra controlled sign acts within Alice's device.

## Recover the overlaps from full answers

Keep the full replies for row 1 at each of the three columns, numbering from zero. Alice returns signs $A_0,A_1,A_2$ and Bob returns $B_0,B_1,B_2$. At column $j$ take two conditional means

$$E[A_j(B_1-B_2)],\qquad E[A_j(B_1+B_2)].$$

They give the real parts of the phase-adjusted overlaps on the following edges, denoted by pairs of basis indices.

| Column | First mean | Second mean |
|---|---|---|
| 0 | 02 | 13 |
| 1 | 01 | 23 |
| 2 | 03 | 12 |

Indeed $A_j$ and $B_1$ use the same unsigned flip. Bob's third observable uses that flip with a minus sign on the first edge and a plus sign on the second. Their difference or sum selects one edge with weight two. The two orientations and the factor $1/4$ in the density matrix give precisely the real part. The referee computes these statistics after play.

First use all phases one. Then use $u=i$ and $v=(3+4i)/5$. Write $c+is$ for the multiplier on each edge, conjugating the lower index's phase. Every $s$ is at least $3/5$. From the two means $R,T$ on that edge recover $G=R+i(cR-T)/s$. If each mean has error at most $\delta$, the imaginary error is at most $3\delta$. One setting cannot suffice even with every reply on every question. All projectors are real, so an imaginary perturbation of the adjusted Gram matrix near identity goes unseen.

[Exact decoder](square_replies.py) and [tests](test_square_replies.py) use rational arithmetic. The result depends on knowing the preparation family and phase controls. It does not identify the physical location of any copy.

[One answer bit per trial](SQUARE_BIT.md) suffices when both informative rows are available. The choice of bit determines which part of the geometry survives.
