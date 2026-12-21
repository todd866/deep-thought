# When minimum memory forces rotation

Use the [selector history](SELECTOR_HISTORY.md) observation rule. Active
forces agreement, idle gives a fresh fair reading, conditionally independent
across probes. A deterministic selector receives no feedback. Allow unequal
starting probabilities. Suppose the full visible law over t ≥ 1 rounds matches
that of independent selector choices with activation probability 0 < p < 1.

**Exactly 2ᵗ selector states suffice and are necessary at minimum.**
For p = 1/3 and ten rounds the minimum drops from 59,049 uniform states
to 1,024 weighted states. Neither count includes the idle probe randomness
or the physical cost of preparing the desired weights.

**At that minimum, if p differs from 1/2 and a reversible update preserves
the weights, the dynamics are rotation of a binary ring up to relabelling.**
Every state returns after t steps. Some have shorter periods. The visible
readings can remain noisy on successive laps.

## Why the dynamics are forced

1. The signed probes recover the probability of every hidden history from
   the distribution of visible records. All binary histories have positive
   probability. At minimum, each labels exactly one state.
2. Advancing shifts the history and appends one bit. The probability of
   the new state equals that of the old one. Cancel the positive weights
   for the overlapping t−1 choices. The appended bit must have the same
   probability as the bit just dropped.
3. With unequal probabilities this forces the same bit. The update rotates
   the history. Conversely, product weights on a rotating ring realise the
   required law and are stationary.

In [Lean](SelectorRing.lean), law uses probability times 2ᵗ.
Theorems extract and recoverMass invert the channel. Theorems lower and
attain establish sharpness. Theorem conjugate constructs the bijection,
including probabilities, readout and dynamics. Its explicit hypothesis
P(F x) = P(x) is the stationary condition for a permutation.

## The fair exception and an observable check

The four-cycle 00 → 01 → 11 → 10 → 00 with uniform phase reads the first
bit. Every two-bit history occurs once. The state returns after four
steps, violating the two-step conclusion. For unequal p the same cycle
with product initial weights can still match the first two choices but
fails stationarity.

At the biased minimum the hidden decision repeats at lag t. Score
agreement +1 and disagreement −1. With independent idle probes the
expected product at that lag is p, versus p² for continued independent
selection. For p = 1/3 the gap is 2/9. This is a distributional test,
not a method for predicting an individual noisy reading.

[Tests](test_selector_ring.py) enumerate all shift-compatible permutations
for lengths one through four. Each suffix has two possible incoming
leading bits, which must map bijectively to the appended bit. The tests
try both permutations independently per suffix and check stationarity.
Run atlas/check-selector-ring.sh and python3 -B -m unittest atlas.test_selector_ring.
