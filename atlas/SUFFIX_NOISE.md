# How far into the past can a noisy coordinate see?

Start at zero. Each binary command b updates the real state to
(x + 2b)/3 + δ, with |δ| ≤ ε. Only the final coordinate is available.
Assume a known finite run length n and exact final observation. Errors
may change arbitrarily between writes. We ask for a worst-case guarantee.

[SuffixNoise.lean](SuffixNoise.lean) proves that the last k bits (1 ≤ k ≤ n)
are uniquely determined for every possible history and allowed disturbance
exactly when

    ε < (3^(n−k) + 1) / (3 (3^n − 1)).

For a guarantee at every finite n ≥ k the condition becomes

    ε ≤ 3^(−k−1).

Thus a tolerance of 0.01 guarantees three recent bits across all lengths.
Four can already be ambiguous after four writes. Each factor of three
in precision buys one further guaranteed bit. Equality in the second
formula works because every finite threshold lies strictly above its limit.
There is no uniform positive safety margin at that boundary.

## Why a decoder cannot do better

The ideal endpoints of words disagreeing in the last k bits have minimum
distance 3^(−k) + 3^(−n). In chronological order a closest pair consists
of n−k ones followed by zero versus n−k zeros followed by one, then the
same k−1 zeros on both. Old commands move the endpoints towards each
other as far as possible before the distinguishing command.

Each new write divides previous errors by three. Total displacement is
at most 3ε(1−3^(−n))/2. Opposite constant drifts attain both extremes.
When twice that displacement reaches the gap, two admissible runs can
land on the very same coordinate. This is an ambiguity across possible
error sequences. A known common calibration offset changes the problem.

The [earlier scalar model](SCALAR_MEMORY.md) separates final readout
error from ongoing perturbations. This result treats ongoing errors only.
It makes no stochastic noise assumption or claim of a universal law for
oscillators. The factor three comes from this particular contraction.

Run `sh atlas/check-suffix-noise.sh` for eleven Lean theorems and
`sh atlas/check-tests.sh -p test_suffix_noise.py` for exact rational
checks of all 45 pairs of lengths through nine writes.
