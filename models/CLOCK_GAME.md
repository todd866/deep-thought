# When can a record reveal which way the clock ran?

Two reversible classical clocks produce the same statistics as fresh fair cards after **any one entry** of a block of length $k+1$ is omitted. With all entries present, one clock's sequence has no detectable orientation. For the other, the best direction guess succeeds with probability 3/4 for every $k\ge2$. The payoff record alone cannot distinguish them.

This is an identifiability example. It assumes an ordered sequence of updates and studies what an observer can recover. It establishes neither a physical origin for time nor an energetic cost of a record.

## The clocks

Start uniformly on words $(x_0,\ldots,x_{k-1})$ of $k$ cards in $\mathbb Z/4$. At each tick read the first card, shift left, and append one card. Fix a known offset $d$. Compare

$$
x_k=d+\sum_{i<k}x_i \qquad\text{and}\qquad
x_k=d-\sum_{i<k}x_i \pmod 4.
$$

Both updates are permutations. Knowing the new word determines the discarded first symbol. Uniform initial state therefore gives the same law at every start time. All randomness comes from selecting that initial state. No mixing or typicality of a single orbit is assumed.

Each equation determines any one missing card uniquely from the other $k$. Thus fixing *any* $k$ slots of the $k+1$ block gives the uniform law on all $4^k$ words. This includes the first and last cards together for $k\ge2$. It does not extend to arbitrarily spaced samples beyond the block. As a control, appending $d+x_0$ lets two endpoint observations reveal $d$ immediately. All three clocks agree on consecutive blocks of length $k$.

With a complete block the first equation reveals $d$ exactly by subtraction. The four offsets give disjoint full laws. A uniform mixture over offsets recovers the independent law on this block. Keep the offset fixed in repeated comparisons.

## Which way round?

A referee shows a block from the known clock, either unchanged or read backwards with equal probability. The second equation says the sum of all cards equals $d$. Reversal preserves that constraint and the uniform law, so no guess beats 1/2.

For the first equation put $m=x_1+\cdots+x_{k-1}$. A forward block satisfies $x_k=x_0+m+d$. The reversed block is also legal exactly if $2(m+d)=0$. For $k\ge2$, $m$ is uniform, so this happens half the time. On the common support both likelihoods are equal. Elsewhere the direction is certain. The optimal success rate is $1/2+1/4=3/4$. If any one predetermined card is missing, both orientations have the same uniform projection and success returns to 1/2.

This tests reversal of the observed order, without a physical time-reversal operation on hidden variables. An invertible dynamical law can generate an order-sensitive stationary observation. A thermodynamic arrow requires additional assumptions.

## What the players can see

Apply the [four masks](LABELS.md) to the eight-win table, once per card. Give each player the same card and only their own question. Conditional on any fixed independent question sequence, either player can decode each card from their question and complete reply. A paired entry here means the two replies for one round. Removing one player's copy alone leaves the other copy available. To test direction, decode cards before reversing, or carry the questions with their answers. A question schedule itself can leak the order.

Every clock fails at precisely cell $(0,2)$, so all win flags agree for the same questions, even in arbitrarily long games. These clocks never exceed the classical ceiling under independent uniform questions. The entire distinction is in the structure of the answers across rounds.

## How much hidden state?

Fix the questions. Suppose $M$ possible initial shared states and conditionally independent private histories reproduce the full paired law of $k$ fresh common cards. Every decoded word must occur on the diagonal. Within each shared state, the support of decoded pairs is a rectangle. Two distinct diagonal entries in one rectangle would force an off-diagonal error. Hence $M\ge4^k$, attained by either clock. This is a bound on classical common states under the given information model. It is not a count of spatial dimensions.

There is a robust version. Let $N=4^k$ and $P_{ii}$ be the probability both decoders report word $i$. For state weights $w_s$ and conditional word laws $a_s,b_s$,

$$
\sum_i\sqrt{P_{ii}}
\le\sum_s\sqrt{w_s}\sum_i\sqrt{a_s(i)b_s(i)}
\le\sqrt M .
$$

The overlap with the uniform diagonal law is $\sum_i\min(P_{ii},1/N)\le\sqrt{M/N}$. Total variation distance at most $\epsilon$ therefore requires $M\ge N(1-\epsilon)^2$. The inequality is sharp when $M=N/r^2$ for an integer $r$. Choose $M$ disjoint groups of $r$ words, choose one group uniformly, and draw independently inside it. Exactly $Mr$ diagonal entries have mass $1/N$, so the overlap is $1/r$. This uses the complete paired law. The score alone has no such implication.

## Verification

[SquareClock](SquareClock.lean) checks both decoders' injectivity, parity, the location of the loss, the rectangle support bound and reversible shift dynamics for arbitrary suffix-dependent permutations. [Exact tests](test_square_clock.py) enumerate both updates through width five, compare all one-entry deletions and check the forward/backward overlap. Run `python3 -B models/square_clock.py` for the offset comparison. The probability and total variation arguments above are hand proofs.

[Longer histories](SQUARE_HORIZON.md) give a finite cutoff for direction information. [One-bit phase measurements](PHASE_DIRECTION.md) test how a change of harmonic affects the order signal without adding observations.

[SquareSeam](SquareSeam.lean) checks unique reconstruction of any missing coordinate for a sum of permuted four-valued symbols, incompatibility of different offsets and the two local reversal identities. Its conclusions are algebraic. The probability calculation still uses uniform initial states.
