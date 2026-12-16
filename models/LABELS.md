# How many shared classical labels buy coordination?

Take uniform independent questions, no communication or discarded trials, and uniform probabilities for the four legal answers on each question. Give the players a common classical seed independent of the questions, with arbitrary weights and independent private coins. Write $S$ for the sum of the nine sign correlations, so $p=(9+S)/18$.

| Maximum seed support | Best classical win rate | Attaining weights |
|---:|---:|---|
| 1 | 1/2 | 1 |
| 2 | 2/3 | 1/2, 1/2 |
| 3 | 7/9 | 1/2, 1/4, 1/4 |
| 4 or more | 8/9 | four quarters |

These bounds also hold if the seed is a latent common cause and each player receives a private stochastic encoding of it. The attainments use access to the seed itself. The proofs below are analytical. The [exact checks](test_square_labels.py) enumerate the constructions and Bob's parity cases.

## Why the third label matters

Condition on a seed of mass $w>0$. Each conditional line probability $q_h$ satisfies $w q_h\le1/4$ by uniformity. Its three conditional sign means satisfy $\sum_j m_j^2=4\sum_h q_h^2-1\le 1/w-1$ by orthogonality on the four legal triples. Conditional independence makes each correlation a product of means. Apply $2ab\le a^2+b^2$ across the nine cells and six lines. The seed contributes at most $3(1-w)$ to $S$. Summing proves the first two rows.

For three seeds use parity. Fix Bob's private tape at this seed. His three odd columns induce one or three odd rows. On an odd row Alice's even triple can agree on at most two cells, giving sign sum at most 1. On an even row the sign sum is 3 for the unique exact answer and −1 otherwise, giving weighted contribution at most $4w q_h-w\le1-w$. Thus the whole seed contributes at most

$$\max(2-w,3w).$$

If all weights are at most half, summing gives $S\le 6-1=5$. Otherwise the largest seed contributes at most $3w$ and the others together at most $7(1-w)$ by [the classical ceiling](SquareLocal.lean), again giving at most 5. The fourth row follows from that same ceiling.

There is a stability consequence for any countable seed. Each atom forces $7-S\ge\min(8w-2,4w)$. Above 7/9 wins every atom therefore has $w\le(9-S)/8=9(1-p)/4$. At 8/9 the seed needs at least two bits of min-entropy, even with unlimited independent private coins.

## Four masks and two private draws

Start from the [eight-win table](SquareLocal.lean) with sole mismatch at $(0,2)$. A two-bit key $(x,y)$ flips cell $(i,j)$ by entry $(i+j)\bmod3$ of $(x,y,x\oplus y)$. Each mask preserves parity. A uniform key makes each line uniform.

Partition keys 00, 01, 10, 11 into groups. Share only the group, chosen proportionally to size. Players independently draw uniform keys inside it. Singletons win 8/9. Inside a pair with fixed $x$, three cells with $i+j=0\bmod3$ always agree and the other six agree half the time. The mismatch lies outside those three. Thus two pairs give 2/3, splitting one pair gives 7/9, and splitting both gives 8/9. A single group gives independent replies.

## Two different comparisons for noisy bits

With fair local bits of correlation $t\in[0,1]$, their law mixes independent bits with weight $1-t$ and identical bits with weight $t$. Marginals stay fixed. The independent part gives 1/2 and the common part at most 2/3. Taking each bit as $x$ and drawing $y$ privately attains the classical optimum $1/2+t/6$.

The [one-Bell-pair strategy](NOISY_LABELS.md) therefore beats this matched classical optimum by $\sqrt{1+t+t^2}/6$ **even at complete label decorrelation**. The 11/102 disagreement threshold concerns the stronger comparison against unlimited classical shared randomness. At the threshold the matched classical score is only $193/306$ and the Bell strategy scores 8/9. Label noise can erase one advantage while leaving the other intact.

[Imperfect uniformity](CAP.md) replaces the exact quarter probabilities by a maximum answer probability and derives the classical optimum for each label budget.

[SquareLabels](SquareLabels.lean) checks the line energy inequality, the three-label aggregation given the parity and atom bounds, the stability inequality and the noisy-bit interpolation. Its threshold result compares the explicit Bell strategy formula to 8/9. The reduction from general probability laws and the proposed quantum converse remain hand arguments.
