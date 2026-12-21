# A single spare state defeats forced recurrence

For length t ≥ 1 and activation probability 0 < p < 1/2 take the
[minimum rotating selector](SELECTOR_RING.md). Keep the same independent
fair idle probes. With 2ᵗ states the matching stationary selector must
return after t steps. With 2ᵗ+1 states it can disagree with its own first
decision after t steps while preserving the exact visible t-window law.
This is one additional state, not an additional bit per state.

## Construction and diagnostic

Set q = 1−p. Split the all-zero word's weight qᵗ into a fixed state's
weight (q−p)q^(t−1) and a new state's weight u = p q^(t−1). Insert the
new zero-reading state immediately after 100…0 on the single-pulse ring.
That ring now has length t+1. Every state on it has weight u, so the
update remains a weight-preserving permutation. Both copies of the zero
word still read t zeroes. Every other word keeps its original t readings.

Exactly two states disagree with their original reading at lag t, giving
probability 2u. Scoring visible agreement as +1 and disagreement as −1,
the lag-t mean product drops from p to p−u. This uses conditional
independence of the idle readings and equality of the two marginals.
At p = 1/3 and t = 10 the difference is 512/59049, about 0.00867.
The first ten readings have exactly the original joint distribution.

[Lean](SelectorSpare.lean) checks the permutation construction, its size,
positive stationary weights, normalisation, exact windows, visible law,
failure of return, disagreement probability and the equal-weight criterion.
The score interpretation follows from [the probe rule](SELECTOR_HISTORY.md).

## Why the repeated word is special

Exact matching forces every word to occur. With one spare state exactly
one word occurs twice. Count ones by position across the states without
probability weights. A permutation makes every position count equal.
The complete set of words contributes the same count everywhere. The
duplicate must therefore be constant. The theorem duplicateConstant
takes this multiplicity description as a premise.

## A second ambiguity at one third

The two zero-word copies in this construction have equal mass precisely
when p = 1/3. Exchange their successors. This inserts the fixed state into
the single-pulse cycle too, extending it to t+2. The two models have the
same (t+1)-window distribution. The exchanged states share t initial
zeroes and merely trade the appended bit. At length t+2 the shorter
cycle contributes a word with a pulse at both endpoints and zeroes in
between. The longer cycle cannot, and all other changed states are silent.
The signed-probe inversion then guarantees distinct visible laws.

This last exchange argument is on paper. [Tests](test_selector_spare.py)
compare the full visible distributions for t = 1 through 6 and verify
the original construction through t = 8 at three biases. Run
atlas/check-selector-spare.sh and python3 -B -m unittest atlas.test_selector_spare.
