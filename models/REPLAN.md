# Can the players recover without undoing the write?

Yes, whenever any two of the four register states in the [unread-register experiment](SQUARE.md) overlap. This holds for the specified four equally weighted branches, with a known preparation, arbitrary local measurements, shared randomness independent of the questions and no communication. The players never touch the external register.

With a perfect copy of one bit, the old plan wins 7/9. A four-cell strategy wins $(7+\sqrt 2)/9$, about 93.49%. A six-cell strategy reaches **95.53%**. It uses the surviving Bell pair. The other pair supplies a common classical label. The [one-pair upper bound](ONE_PAIR.md) shows that the six-cell value is exact for projective measurements on the remaining Bell pair. A [separate argument](QUBIT.md) extends this ceiling to general qubit measurements for the balanced one-bit copy.

## Use four cells for a CHSH game

Number rows and columns from zero. Write 1 for a minus sign. Alice's three possible replies are $(a,a,0)$, $(a,a,0)$ and $(1,0,1)$. Bob's are $(b,b,1)$, $(b,1-b,0)$ and $(0,0,1)$. Each chooses the bit using only their own question and local system.

The products are legal and the five cells in the last row or column always agree. For the remaining four, agreement means $a\oplus b=ij$ on row $i$ and column $j$. Thus a parity game that beats three wins in four suffices.

## Find a surviving pair

Partition the four basis indices into two pairs. Each player locally measures which pair contains their index, preserving coherence within that pair. They get the same pair, each with probability one half. Keep both outcomes. After relabelling the two basis indices in a block as 0 and 1, the conditional density matrix on $|00\rangle,|11\rangle$ is

$$
\frac{1}{2}\begin{pmatrix}1&z\\\bar z&1\end{pmatrix},
\qquad z=\langle e_1|e_0\rangle.
$$

Let $r=|z|$ and $t=\sqrt{1+r^2}$. Alice measures $Z$ or $X$. Bob measures the matrix with diagonal $(1,-1)/t$ and upper and lower off-diagonal entries $\pm z/t$ and $\pm\bar z/t$, choosing plus for column zero and minus for column one. Its square is the identity. Contracting the two matrices with the density matrix gives correlations $1/t,1/t,r^2/t,-r^2/t$ in row order. The last cell requires opposite signs. Including the five certain wins, the score is $(7+t)/9$.

For overlap magnitudes $r,s$ in the two blocks this gives

$$
p=\frac{14+\sqrt{1+r^2}+\sqrt{1+s^2}}{18}.
$$

**Exactly when is some advantage possible?** The three pairings cover all six possible overlaps. A single nonzero one makes this score strictly greater than 8/9 for a suitable pairing. If all vanish, tracing out the register leaves a uniform mixture of matching classical basis states. Any local measurements on this mixture reduce to shared randomness and private replies. [The classical bound](SquareLocal.lean) then applies, and is attainable. This establishes the boundary for advantage while leaving the optimal score at general preparations open.

The distinction can remain invisible in solo records. [One fair shared bit suffices](SOLO.md) for the six-cell plan. The following larger mask also works on any legal strategy. Before receiving the questions, sample a shared binary square uniformly from the 16 having even parity on every line. Each player adds the corresponding line to their answer modulo two. Both change their intersection bit identically. Each line of the mask is uniform on four even triples, so each complete reply is uniform on four legal triples irrespective of the underlying strategy.

## Use a longer cycle on an intact pair

When a block has unit overlap, remove the known relative phase locally. On this Bell pair take six settings around the cycle $A_0,B_0,A_1,B_1,A_2,B_2$. Setting $k$ uses $Z\cos(k\pi/6)+X\sin(k\pi/6)$, starting at zero. The Bell correlation equals the cosine of the angle difference because the equal-axis correlations are one and the cross terms vanish.

The [reply table](SquareCycle.lean) makes the three cells outside the cycle agree automatically. The five consecutive edges require equal raw bits. The closing edge requires opposite bits. Its angle difference is $5\pi/6$, so all six signed correlations equal $\sqrt 3/2$. This scores $2/3+\sqrt 3/6$. In a block with zero overlap use the classical plan. Both players know their common block and can choose accordingly.

## Checks and limitations

[Lean](SquareRecover.lean) checks the parity embedding, the measurement coefficients, optimization for the specified axes and the criterion over three pairings. The density matrix reduction and the separable-state argument above are mathematical steps outside that file. [Tests](test_square_recover.py) check the masks, directly contract sample complex matrices and compare all 256 two-bit label maps with the old plan.

| Label maps | Coherent blocks in the best pairing | Four cells | Six cells on coherent blocks |
|---:|---:|---:|---:|
| 24 | 0 | 88.89% | 88.89% |
| 192 | 1 | 91.19% | 92.21% |
| 40 | 2 | 93.49% | 95.53% |

Four of the last forty maps are constant. The original plan already wins perfectly there. For **all 228 partial copies** the original plan falls below 8/9 and the paired plan exceeds it. Counts enumerate functions, with no probability distribution over physical devices assumed.

```sh
python3 -B models/square_recover.py
python3 -B -m unittest models.test_square_recover
```

Replanning requires knowledge of the relevant overlaps and the ability to execute different measurements. The guarantee is ideal and can be arbitrarily small. It gives no noise tolerance independent of the preparation and supplies no estimate of the actual state of the Willow processor.
