# The first observable arrow in a noisy clock

Take a uniformly phased repetition of 001011. Encode each bit in the
parity of an otherwise uniform M-bit block, independently conditional on
the cycle. Hide the boundaries with an independent uniform offset. Flip
each recorded bit independently with probability p. Let c = 1−2p and
ρ = c^M. Assume M ≥ 2 and c ≠ 0.

| Observable | Exact result |
|---|---:|
| Fewest selected bits revealing playback direction | 3M |
| Shortest consecutive clip revealing direction | 4M |
| Forward/reverse total variation at either first witness | 2 abs(c)^(3M)/(3M) |
| Minimum autonomous generator states | 6(2M−1) |

For M = 5 without flips, a player with equal prior odds can identify
playback direction with probability 17/30 using 15 carefully placed
readings. The full 20-bit clip gives exactly the same optimum. At 10%
flips that accuracy falls to about 50.235%. The exact state requirement
remains 54. At 50% flips every bit is independent and fair, one state
suffices and playback direction is unobservable.

## Lifting a first difference

For any stationary source, reversal of the encoded law is encoding of
the reversed law. Reversing a block preserves its parity and uniform
conditional distribution. Independent output flips replace the source
by its version with independent parity flips of probability (1−ρ)/2.
Within each resulting parity class the blocks remain uniform.

Suppose the first consecutive source length distinguishing the two laws
after parity noise is L. Until LM bits no alignment contains L whole
blocks. Each edge fragment is independent fair noise even given the
source, so the two clip laws agree. At LM exactly one alignment, of
weight 1/M, contributes a difference. The parity decoder partitions its
words into disjoint classes with identical conditional laws in either
direction. Summing absolute differences over each class shows that TV
is exactly source TV divided by M. This argument needs no Markov property.

Every stationary binary source agrees with its reversal on three
consecutive bits. For 001011 the four-bit words of the six rotations
are distinct and two also occur backwards. Thus TV is 2/3. By the
[cubic rule](ARROW_NOISE.md), parity noise multiplies this by |ρ|³.

## How many readings are essential?

Every stationary binary source agrees with its reversal on every pair
at every lag, since the two one-bit marginals agree. Fewer than 3M
selected positions contain at most two full words for any alignment.
All remaining positions are independent fair bits conditional on the
source. The same lower bound holds for adaptive reads by considering
each transcript leaf and the positions it fixes.

Read all bits in blocks numbered 0, 1 and 3 relative to a proposed
boundary. Multiply their signs, using +1 for zero. The aligned source
mean is 4/6 forward and −4/6 backward by summing over six rotations.
Misalignment leaves an incomplete block and contributes zero. The two
means become ±2c^(3M)/(3M). For a binary sign the total variation is
half the absolute difference in means. This attains the entire clip
distance. The omitted block matters for the elapsed span even though
none of its readings are needed.

## Why the large memory requirement survives noise

The state records the six-cycle phase and, within a block, either a
boundary or an interior position with one running parity bit. Generate
M−1 fair bits and choose the final bit so that the block sign has mean
ρ times the cycle sign. Advance the cycle. This uses 6(2M−1) states.

Both infinite halves identify the joint phase (cycle position and
block offset) almost surely. At the correct alignment, sign averages
on each residue modulo six converge to the six rotated means. These
are distinct rotations for every nonzero ρ. Wrong alignments give fair
independent signs by the [mask bijection](PARITY_SOURCE.md). The same
argument works backwards. In particular, because the reversed cycle
is no rotation, sufficiently long records identify direction with
probability tending to one.

Use a past/future table whose row and column record their inferred
joint phase and, at interior cuts, the observed partial parity sign.
Different phases never pair. Each boundary contributes rank one.
For a split block with cycle sign s the conditional table has entries
(1+sρab)/4 for signs a,b. Its determinant is sρ/4, so each split
contributes rank two. The joint rank is 6(2M−1). Any autonomous
finite-state generator makes past and future conditionally independent
at the state cut, hence bounds this rank by its state count. Equivalently,
finite phase estimates converge to this nonsingular table, so sufficiently
long finite windows also certify the bound.

## Physical scope and checks

A reversible realisation advances the joint phase by one and shifts a
two-sided tape of independent random seeds. A seed per block chooses
the entire word and the readout selects its current bit. The inverse
undoes the tape shift at the boundary and decrements the phase.
Playback asymmetry here depends on the chosen cyclic order and sensor.
It does not establish thermodynamic dissipation or explain why updates
exist. The finite state count charges persistent memory with fresh
randomness supplied separately.

[Lean](ParityArrow.lean) verifies the disjoint-class TV identity,
counting implication, attenuation exponent and both sign sums.
[Audit](check-parity-arrow.sh). The probabilistic reduction and state
argument are on paper. [Exact tests](test_parity_arrow.py) enumerate
short clip laws, small subsets, rotations and split ranks using the
[calculator](parity_arrow.py).

[Long-record error](ARROW_RATE.md) identifies the crossover between alignment and direction errors.
