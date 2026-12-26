# The shortest loop that looks random at a fixed resolution

For the fixed mixing binary source in [Arrow Twin](ARROW_TWIN.md), a single
repeating history with a uniformly sampled starting phase can match the
entire distribution of N consecutive bits. Its **minimum period** is

    P(N) = 23 × 2^(k−1),    k = max(1, ceil((N−2)/11)),    N ≥ 1.

| Clip length N | Minimum period |
| --- | ---: |
| 1–13 | 23 |
| 14–24 | 46 |
| 25–35 | 92 |
| 36–46 | 184 |
| 47–57 | 368 |

The matching includes all shorter marginal laws. The same fixed source
works for every N. The loop changes with the horizon. A fixed loop has
zero entropy rate while the source has 2/23 bits per update. Both admit
the [same direction test](ARROW_SLIP.md) tolerating one flipped bit in
eleven. Phase averaging on the loop is also exact counting along one orbit.

## Construction

Use M = 1011100010 and the words A = 0M and B = 01M. The target chooses
independent fair words with a stationary bit origin. The first return
property of M makes every occurrence a word end. The words have a common
two-bit prefix 01 and distinct third bits.

Take a binary de Bruijn cycle of order k, then replace its letters by A
and B. For existence, the graph with (k−1)-letter vertices and k-letter
edges from prefix to suffix is balanced and strongly connected (append
the destination). An Euler circuit reads each k-letter word once, including
the wrap. Half the letters are each kind, hence the stated bit length.

At word boundaries the next k choices have exactly the fair joint law.
To count clips at bit origins, sum their indicators over the starting
positions in one word, average at boundaries, then divide by the mean
length 23/2. This formula holds for both the loop and the stationary target.
Split the positions into two classes.

* Inside M, each of the ten offsets occurs once per word regardless of
  which word it is. The remaining fixed suffix, k following words and two
  common bits of the next word suffice through length 11k+2.
* Before M, the current choice determines the available offsets and their
  suffixes of length at least eleven. The next k−1 choices and two common
  bits suffice. Again only k successive choices affect the count.

Thus all bit probabilities agree through 11k+2. No uniqueness of clips at
different phases is needed. The same argument sharpens the register bound
in Arrow Twin with k = m+1.

## Necessity for any candidate loop

For k = 1 the one-bit probability of a one is 11/23, forcing period divisible
by 23. For k ≥ 2 consider the clip

    A repeated k−1 times, then 010.

It has length 11(k−1)+3, the first length in this range. Its initial 0M
forces an A boundary since the last bit before M is 0 only for A. The
remaining complete words and final three bits force exactly k A choices.
Its probability is therefore 2^(-k)/(23/2) = 1/P(N). On a uniform loop
of length L every event has probability an integer divided by L. Hence
P(N) divides L, even for loops using a different encoding. The construction
attains the bound. One bit past each range the next witness doubles it.

The result measures the cost in distinct phases of a deterministic cycle,
not a universal cost of stochastic simulation. Separate clips sampled at
independent uniform phases agree. Longitudinal samples spanning more than
N bits can expose repetition.

[Lean](ArrowPeriod.lean) checks the common prefix and separating bit, the
arbitrary-list length and agreement lemmas, horizon arithmetic and the
reciprocal-probability divisibility step. [Audit](check-arrow-period.sh).
[Tests](test_arrow_period.py) compare full cyclic histograms with independently
enumerated fair-word laws for orders 1–10 and check the boundary witnesses.
The Euler construction, stationary counting and witness interpretation
are paper arguments.

[Allowing statistical error](ARROW_BUDGET.md) changes the asymptotic memory cost and gives a Gaussian transition between agreement and distinguishability.
