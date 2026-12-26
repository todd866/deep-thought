# One bit of directional memory makes the surviving histories uniform

In the [three-bank construction](RUN_CLASSES.md), impose a local balancing
rule. The three counts of written bits must differ by at most one after
every write. At each write choose a uniformly random unused label in
the selected bank, independently of the direction process. The recoverable
history Y is the ordered list of runs with the set of labels in each run.
It is the most a square-consistent register can retain.

**Pick the first direction fairly. Whenever the counts are equal again,
keep the previous direction with probability 2/3 and reverse with
probability 1/3. This samples every balanced run list uniformly.**
One persistent direction bit suffices in addition to the visible bits.
No table of numbers of possible continuations is required.

## Why this works

From equal counts, the first legal write chooses one of the two directions
on the parity cycle. Balance forbids immediately repeating that bank.
Continuing round the cycle for two more steps is then forced. These three
steps use every bank exactly once. Thus k layers are specified by k
directions. The current counts identify layer boundaries.

For any direction word with r reversals, the underlying bank word
determines the directions uniquely. At each reversal two consecutive
writes in the same bank meet across a layer boundary. These pairs are
disjoint. No other runs have more than one write. Both orders of each
pair are possible and indistinguishable in Y. Each run list for this
direction word therefore has exactly 2^r labelled schedules.

Before grouping, each direction word admits (k!)³ label schedules. The
number of balanced lists is consequently

    B = 2 (k!)³ (1 + 1/2)^(k−1).

The proposed direction law gives the word mass
(1/2)(2/3)^(k−1−r)(1/3)^r. Multiply by 2^r/(k!)³ to get exactly
1/B per list. This maximises Shannon entropy even among arbitrary
distributions on the balanced lists. With independent uniform labels
it uniquely fixes the joint law of directions, since the list reveals
the word. The marginal choice of either direction remains fair.

## How much does memory buy?

For any direction word law D independent of the shuffles,

    H(Y) = 3 log₂(k!) + H(D) − E[number of reversals].

Each reversal hides precisely one bit of label order. For independent
directions with possibly different probabilities pᵢ of clockwise motion,
put xᵢ = pᵢ−1/2. The expected switch count is
(k−1)/2 − 2 Σ xᵢ xᵢ₊₁. The binary entropy bound
H₂(pᵢ) ≤ 1 − 2 xᵢ² / ln 2 follows by integrating its second derivative
−1/(pᵢ(1−pᵢ) ln 2) ≤ −4/ln 2 about the midpoint, with continuity at the
ends. Since 2 Σ xᵢ xᵢ₊₁ ≤ 2 Σ xᵢ², independent fair directions uniquely
maximise retained entropy in that class. Their value is
3 log₂(k!) + (k+1)/2. The improvement from remembering direction is

    (k−1) [log₂(3/2) − 1/2] ≈ 0.08496 (k−1) bits.

The comparison class sees just the counts at each layer boundary and
uses fresh randomness. It may bias choices by layer. This is not a
lower bound against controllers that use label identities as extra
memory or correlate label choices with direction.

| Writes | Independent fair directions | One direction bit | All histories, unrestricted balance |
|---:|---:|---:|---:|
| 6 | 4.500 | 4.585 | 5.000 |
| 15 | 23.721 | 24.061 | 26.389 |
| 30 | 70.873 | 71.638 | 78.037 |
| 60 | 193.732 | 195.346 | 210.797 |

Entries are bits of entropy. The final column is the logarithm of the
full count, an upper bound for any sampler. At most two banks are
available per write, so that count is at most 2^(3k)(k!)³. The balanced
rule therefore loses at most O(k) bits relative to unrestricted capacity
while achieving at least 3 log₂(k!) bits. Its fraction of capacity tends
to one. Even the independent rule attains that leading order.

The controller's one bit selects future writes. Storing the resulting
list separately still costs ceil(log₂ B) bits in fixed width. The
increase in retained history is not information created out of one bit.
The reader draws new random labels at every step. No energy advantage
or spontaneous selection of the rule has been assumed or established.

## Checks

[Lean](BalancedRuns.lean) checks cancellation of reversal weights,
the product sum, the switch identity, a bias bound and a logarithmic
inequality for the optimal switch probability. The combinatorics and
entropy comparison are paper proofs. [Audit](check-balanced-runs.sh).
[Tests](test_balanced_runs.py) enumerate labelled schedules through
k = 3, independently enumerate balanced bank words there, and verify
multiplicity cancellation through k = 10. [Calculator](balanced_runs.py).

[Can visible bits replace private memory?](LABEL_MEMORY.md) allows arbitrary label-dependent policies and proves a uniform separation.
