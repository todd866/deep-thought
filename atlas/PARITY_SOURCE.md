# Hiding a process in the clock

Replace the independent block parities of [Parity Clock](PARITY_CLOCK.md)
by a stationary ergodic binary process X. For each symbol choose a uniform
M-bit word with that parity, independently given X, and randomise the
alignment uniformly. M ≥ 2. This stationary record carries both an
alignment and the source's own temporal organisation.

## What survives

Any set of readings containing no complete word is uniform conditional on
the entire source and alignment. Flipping an omitted bit exchanges the
parity classes without changing any selected bit. More generally, if every
k distinct source bits are independent fair bits, every (k+1)M−1 distinct
output bits are independent fair bits. At most k whole words are included.

Correct alignment returns X exactly by taking parities. Every fixed wrong
alignment returns independent fair bits even conditional on X. Indeed let
Uⱼ be the parity of the prefix omitted from word j. These are fresh fair
bits. A displaced reading is Xⱼ XOR Uⱼ XOR Uⱼ₊₁. Given the initial mask
and source, the displaced readings determine all later masks bijectively.

If X is not the fair independent process, some finite word frequency
differs from the fair value. By ergodicity each infinite half identifies
the unique correct alignment almost surely using that frequency. No
finite deadline follows. A source computation can thus be read back at
one symbol per M readings once aligned. This assumes a source and fresh
random masks and does not generate computation from randomness alone.

## Exact information ledger

Write h for the source entropy rate in bits and E for its finite mutual
information between semi-infinite past and future. For the non-fair-iid
case described above, the output has

    h_out = (M−1+h)/M
    E_out = log₂ M + E + (1−1/M)(1−h).

Conditioning on the phase costs at most log₂ M bits per record. Complete
words add M−1 fresh bits each and edge fragments have bounded length,
giving the rate. For mutual information the phase is recoverable on both
sides and contributes log₂ M. At a boundary the remaining contribution
is E. At an interior cut write P, X₀, F for the source past, split symbol
and future. The prefix parity U is fair, the suffix parity is U XOR X₀.
The remaining within-fragment choices are independent given the parities.
The contribution is therefore

    I(P;F) + 1 − H(X₀ | P,F) = E + 1 − h,

using E = I(P;F) + H(X₀ | F) − H(X₀ | P,F) and stationarity. The
exception is important. An independent fair source gives independent
fair output, no accessible alignment and zero excess entropy.

## A finite and sharp example

Let X be a stationary symmetric two-state chain that keeps its bit with
probability p in (0,1), p ≠ 1/2. Put λ = 2p−1. Every 2M−1 distinct readings
are independent fair bits, but the sign product of 2M consecutive readings
has expectation λ/M. Only the alignment containing two full words contributes.

**The exact minimum generator size is 4M−2 states. The joint probability
matrix of past and future words reaches that rank precisely when each
window has length at least 3M−2.** Matrix rank here refers to the probability
law, not inference from a single short sample.

Store the previous source sign x at a boundary. After i = 1,…,M−1 bits
of the current word, also store their parity sign a. Emit fair bits until
the final position. There draw the new source sign from x and emit the bit
making the parity agree. There are two boundary states and four states
per interior position, all of positive stationary probability.

Conditional on the cut state, past and future are independent. The joint
word matrix factors as past conditional columns times the positive diagonal
state probabilities times the transpose of future conditional columns.
To prove full rank on either side it suffices to span all functions on
states by expectations of observable sign products conditional on state.

* **Phase indicators.** On the future side take windows of 2M bits
  starting at offsets 0 through M−2. Their conditional sign means are
  λ when the start aligns with a boundary and zero otherwise. An
  unaligned far endpoint includes a proper part of a fresh word. The
  same argument backwards uses windows ending 0 through M−2 bits before
  the cut. The symmetric chain has the same transition law backwards.
  On each side the constant supplies the one missing phase indicator.
* **Interior directions.** At phase i put d = M−i. The next d and d+M
  bits have conditional sign means λax and λa, respectively. The last i
  and i+M past bits have signs a and ax. Each probe has zero conditional
  mean at all other phases because its far endpoint is unaligned. For a
  third direction, take the next complete word after skipping d bits,
  giving λ²x, or the previous complete word after skipping i past bits,
  giving x. These shifted M-bit probes likewise vanish at other phases.
  Thus on each interior phase both sides span 1, a, x and ax.
* **Boundary direction.** The adjacent M-bit products give λx on the
  future side and x on the past side, supported only on the boundary.

All probes fit in 3M−2 positions. For necessity, average a side's
conditional laws over the signs within each phase. At length 3M−3,
at most M−2 phases contain two full words. At least two phases have
at most one, so their averaged laws are identical fair words. This
linear dependence persists for shorter lengths. Hence neither side can
be shortened. Any r-state autonomous generator factors through its cut
state and has joint rank at most r, proving minimality.

For M = 5 and p = 3/4, the first nine readings look fair even if widely
separated. A ten-bit consecutive product has mean 1/10. Thirteen bits
on each side are necessary and sufficient for rank 18. For p = 1/2
the rank instead stays one at all lengths.

## Checks

[Exact arithmetic](parity_source.py) propagates prefix rows and suffix
columns through the two labelled transition matrices, retaining a basis
at each length. Shorter word spans embed by marginalising outer bits.
[Tests](test_parity_source.py) confirm the rank threshold for M = 2…8
and p = 1/4, 3/4, plus small word probabilities and mask counts.

[Lean](ParitySource.lean) verifies both mask inversions, the two-state
transition kernel's trivial nullspace and a complementary split-matrix
lemma. In the latter, grouping by prefix and suffix parity gives blocks
A,B on the first row and B,A on the second. For transition matrix T,
A and B are proportional with the same positive factor to T diag(1,0) T
and T diag(0,1) T respectively, by conditioning on the split symbol.
Their sum and difference are invertible. The finite window and entropy
arguments above are paper proofs. [Audit](check-parity-source.sh).

[Parity Arrow](PARITY_ARROW.md) computes the first observable time asymmetry for a hidden six-cycle.
