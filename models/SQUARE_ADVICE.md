# What a clue about the row buys

In the [uniform magic square](SQUARE.md), suppose Alice can send Bob one randomized message about her current row before he answers. They can share an independent seed. Bob's column stays uniform and independent of the row, seed and message. No reply travels back. All answers obey their line parity. Count the information about the row in the message **conditional on the shared seed**, in bits per round. This is a Shannon information cost. A binary message still uses one binary symbol.

For a required win probability $s$ from $8/9$ to 1 put $q=3(1-s)$. Write $h$ for binary entropy in bits. The minimum information costs in this model are

| Message alphabet | Minimum bits | At 98.30% | At perfect play |
|---|---|---:|---:|
| At least three symbols | $\log_2 3-h(q)-(1-q)$ | 0.34533 | 0.58496 |
| Two symbols | $\frac23(1-h(3q/2))$ | 0.40685 | 0.66667 |

[Google's reported mean](https://research.google/blog/a-game-you-cannot-win-unless-you-have-a-quantum-computer/) supplies a numerical target only. This calculation makes no inference about communication on the processor.

## The least likely row

Fix the seed and message. Let $p$ be the posterior row distribution and $u=\min_i p_i$. For a given message each player has a local response table. Private randomization can be sampled as a table of conditional replies for each possible local input, assigning arbitrary legal replies at inputs of zero probability. This preserves each pair's response distribution. The parity obstruction forces some disagreement and every cell weighs at least $u/3$. The conditional loss is therefore at least $u/3$.

Alice flips the first two signs of row zero, leaving everything else positive. Bob flips row zero in columns zero and one. In column two he flips only a least likely row. The unique loss costs exactly $u/3$. Alice's plan works across all messages. [Lean](SquareAdvice.lean) proves this weighted lower bound and the matching plan using the [parity obstruction](SquareLocal.lean). The entropy arguments below are separate written proofs.

## Why the costs are sharp

For any successful protocol $\mathbb E u\le q$. At fixed minimum $u$, the largest posterior entropy is $h(u)+1-u$, attained by splitting the remaining mass equally. This function is concave and increasing up to $1/3$. Averaging gives the first lower bound. Achieve it by naming the actual row with probability $q$ and each other row with probability $(1-q)/2$. The named row is the one Bob should sacrifice.

For binary messages, fix the seed. Label the two least likely rows for messages zero and one as rows zero and one, respectively. If a single row minimizes both posteriors, uniform prior forces every positive-weight posterior to be uniform, so distinct choices are possible. Let $B$ denote that the actual row belongs to this pair. Conditional on $B$, the row is a fair bit. Guess the opposite of the message. The conditional error is $a=3\mathbb E[u\mid\text{seed}]/2$, since an error means that the actual row equals the sacrificed row. By the chain rule, information about the row is at least $2/3$ times the information on this pair. Given the message, the error bit determines the row on the pair, so the latter information is at least $1-h(a)$. Average over seeds and use convexity on $[0,1/2]$. Equality follows by naming the actual row with probability $3q/2$ on the pair, otherwise naming its partner, and sending a fair coin on the third row.

## Can the record expose the message?

Use independent shared randomness to rotate the three row names, choose the special column uniformly and multiply both tables by the same uniform sign grid of even parity on every line. The grid has four free signs. Its restriction to a row and column is uniform over the eight even line pairs agreeing at the crossing. Each restriction has two extensions. The mask preserves success and makes every legal answer pair of that success class equally probable.

Consequently for **each** question pair, each of the eight winning replies has mass $s/8$ and each losing reply has mass $(1-s)/8$. At perfect play the [exact tests](test_square_advice.py) compare the [classical protocol](square_advice.py) with the [two-Bell-pair projectors](square_record.py) on every answer pair. The two laws coincide. At 98.30% this constructs a symmetric example with the reported average. The actual noisy device can have different correlations.

The classical model without messages still has the [8/9 ceiling](SquareLocal.lean), regardless of hidden dimension. An output log alone cannot certify the causal restriction. To test a proposed reversible substrate, specify whether anything downstream of the current row can reach Bob before his answer, including through a shared mode.

## Even the message log can look independent

In this construction the raw symbol is independent of **both questions and both answers jointly**. Given a row and either alphabet, averaging over the shared shift makes each symbol equally likely. Conditional on a symbol and the row, the probability that the sacrificed row equals the queried row is still $q$. For three labels this follows from the diagonal entry $q$ and column sum 1. For two labels it follows from the diagonal entry $3q/2$ and column sum $3/2$. The special column remains uniform and the independent mask then gives the same conditional answer law for every symbol.

The dependence appears when the shared shift is known. For a control, replace the message with a fresh uniform symbol while keeping the shift, masks and response functions. Now the sacrifice hits with probability $1/3$ and success falls to $8/9$. Independence in a passive log and the effect of intervening on the message are different tests.

[Repeated play](SQUARE_REUSE.md) exposes a reused rotation through two-message correlations. Perfect play with a private binary message stream needs at least one bit of shared seed entropy per round, even with unrestricted local memory.
