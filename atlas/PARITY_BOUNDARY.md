# A terminal observation changes the memory requirement

Take the [reversible reader](PARITY_SIZE.md) and require that the XOR
of all its errors depend only on its starting state. Previously this
had to hold across both possible terminal readings with the same label.
Now the last reading is fixed at zero. Every preceding sample and every
initial state remain admissible. Updates and guesses still use one
time-independent rule, with no step count supplied.

For an even length n = 2d ≥ 2 the minimum number of binary hardware
cells drops from **2d to d+1**. [Lean verifies both bounds](WindowBits.lean)
in the theorem exactBits. The result counts whole binary cells,
leaving the exact minimum number of individual states open in general.

| Transitions | Either terminal with a common label | Fixed zero |
|---:|---:|---:|
| 2 | 2 bits | 2 bits |
| 4 | 4 bits | 3 bits |
| 10 | 10 bits | 6 bits |
| 100 | 100 bits | 51 bits |

## A reader with one phase bit

Use a phase bit and a d-bit word. If the phase is one, rotate the word
right by one. In both phases XOR the current input into its first bit
and flip the phase. If the new phase is one, guess the next reading b
as the change. Otherwise guess the new first bit. All updates are
permutations conditional on the sample.

[ParityHalf](ParityHalf.lean) proves that after 2d transitions ending
in zero, the error parity equals the XOR of the initial word. Neither
initial phase needs to be selected. If the last bit changes to one,
the error parity flips for initial phase zero only. The endpoint matters
even though the device receives no special end signal.

## Why all readers have a constraint

Write Pₐ for a hardware update, g(s,a) for the guess at state s given
the next observation a, and ⊕ for XOR. Put f(s) = g(s,0) and

    V₀ = f
    Vᵢ₊₁(s) = f(s) ⊕ Vᵢ(P₀s).

[ParityBoundary](ParityBoundary.lean) proves that a label L works for
n ≥ 1 precisely when for both a and every s,

    g(s,a) ⊕ Vᵢ(Pₐs) = Vᵢ₊₁(s)     for 0 ≤ i < n−1,
    a ⊕ Vₙ₋₁(Pₐs) = L(s).

The proof removes the newest transition successively. The score includes
a correction for the current endpoint. Reversibility makes every state
reachable, so the intermediate identities must hold everywhere.

Follow the all-zero orbit Xᵢ(s) = f(P₀ⁱs). [ParityEnds](ParityEnds.lean)
proves that the permutation P₁ composed with the inverse of P₀ preserves
X₁ through Xₙ₋₂ and flips X₀ ⊕ Xₙ₋₁. Therefore for a uniform starting
state, conditional on any middle word of positive probability, endpoint
agreement and disagreement have equal probability. This uniform law is
a counting device independent of how the actual reader is prepared.

## Counting proof verified in Lean

For each starting state, count the states agreeing with its readings on
a chosen interval. Write Aⱼ for the mean logarithm of this count over
uniform starting states for intervals of length j. All offsets give the
same mean because the zero-input update is a permutation. A₀ = log |S|
and Aⱼ ≥ 0. The Lean code uses sums and natural logs.

Pair a state with its image under the endpoint symmetry. For each
endpoint, condition on the j adjacent interior readings, where
0 ≤ j ≤ n−2. Within this group take the fraction of states matching
the observed endpoint. There are four fractions, one for each member
of the pair at each end. At the end where the readings differ, the
two fractions sum to at most one, so their product is at most 1/4.
At the other end both are at most one. At j = 0 every fraction is
strictly below one since both symbols occur.

[WindowCount](WindowCount.lean) proves this inequality in logarithms.
Averaging over the permutation pairs gives

    4(Aⱼ − Aⱼ₊₁) ≥ 2 log 2, with strict inequality at j = 0.

For the full word, the two states agree on the interior and differ
on an endpoint. The two full-word counts sum to at most the interior
count. The same product argument gives Aₙ₋₂ − Aₙ ≥ log 2. Telescoping
therefore gives 2 log |S| > n log 2 for n ≥ 3, including odd n.
For n = 2 the symmetry demands both agreeing and disagreeing adjacent
readings. No permutation of at most two states can supply both.

[WindowBits](WindowBits.lean) combines this strict lower bound with
the alternating reader. The theorem uses parameter d−1 for 2d steps.
The minimum is exact in whole bits. For example at 100 steps the
number of states is strictly above 2⁵⁰ and at most 2⁵¹ suffices.

## Alternative entropy argument on paper

Use bits. Since P₀ is a permutation the process X is stationary. Write
Hⱼ for the entropy of a consecutive j-symbol block, H₀ = 0, and
hⱼ = Hⱼ − Hⱼ₋₁. Conditioning reduces entropy, so hⱼ is nonincreasing.
The endpoint XOR has one bit given the middle. The pair of endpoints
therefore has at least one bit given the middle. Thus

    hₙ₋₁ + hₙ = Hₙ − Hₙ₋₂ ≥ 1.

Consequently hⱼ ≥ 1/2 for j ≤ n−1. Moreover disagreement probability
1/2 forces the common probability of a one at either endpoint into
[1/4,3/4] by the union bound applied to ones and to zeros. Thus
h₁ ≥ h_bin(1/4) ≈ 0.8113, where h_bin denotes binary entropy. For n ≥ 3,

    log₂ |S| ≥ Hₙ ≥ h₁ + (n−3)/2 + 1 > n/2.

The first inequality holds because the word is determined by the
initial state. Hence n = 2d requires at least d+1 whole binary cells.
For n = 2, disagreement holds on exactly half the states. The number
of disagreements along each permutation cycle is even, so four divides
the state count. This also gives the claimed bound for d = 1.

## Relation to the thermal model

Take one thermal bit z, d−1 fair bits and a fair phase. Use the d−1
bits as the first coordinates of the word, choosing its last bit so
the XOR is z. This bijective encoding makes the only nonuniformity a
function of the initial word parity. For independent fair samples and
terminal zero, [transition recovery](TRANSITION_ERRORS.md) assigns to
each error word e and final hardware state a unique input pair. Its
probability is

    Pr(z = parity(e)) / (2ᵈ · 2ⁿ).

Hence the final hardware is uniform, every proper subset of the errors
is fair and independent of z, and the full parity recovers z. The
[thermal calculation](TRANSITION_HEAT.md) is unchanged. This application
is a paper consequence. It assumes the endpoint condition and specified
coupling. Preparing or selecting that endpoint may have its own cost.
It gives no unconditional resource saving for arbitrary streams.

Run atlas/check-parity-boundary.sh, atlas/check-parity-ends.sh and
atlas/check-parity-half.sh. The independent tests in test_parity_boundary.py
cover both endpoints through ten transitions, the middle-word symmetry
through fourteen, and every four-state zero-input permutation and labelling
for the four-transition lower bound.

The counting proof checks are atlas/check-window-count.sh and
atlas/check-window-bits.sh. The latter includes the alternating reader.
The exact-fraction tests in test_window_bound.py check stationarity,
paired products and the full-word bound through ten transitions.

[Odd lengths and the converse](ODD_WINDOW.md) gives a reader directly
from the middle-preserving symmetry and proves the final joint law
for every implementation with the stated preparation.
