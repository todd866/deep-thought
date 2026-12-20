# Exact identification can cost billions of trials

Compare two equally likely systems. One keeps its state and one resets
it after the first response. Both begin each independent trial with one
trit set to 1 and all other trits zero. The observer knows this preparation
and both laws. In each trial it sees all public labels in both rounds.
It does not see the random inputs.

With the [highest-order input distribution](HIGH_ORDER.md) at c = 0,
even the optimal decision rule needs **at least** the following numbers
of trials for 75% average accuracy.

| Sites | Independent two-round trials |
|---:|---:|
| 1 | 84 |
| 2 | 766 |
| 5 | 710,544 |
| 10 | 63,108,872,418 |

These are necessary counts. The proof supplies no guarantee that these
counts suffice. The two-round distribution identifies the laws exactly
in the infinite-data limit. With control over the inputs, the
[diagnostic experiment](TEMPORAL.md) distinguishes them with certainty
in one two-round trial. This changes how the system is stimulated.

## Calculation

At n ≥ 1 sites, the total integer weight of either output distribution
is M = 625^n (16^n + 1 + c). The absolute differences of the two
unnormalised tables sum to L = 1024^n / 8. The first-round score has
absolute sum 32^n. In round two the one changed trit contributes a
difference of 4, multiplied by 32^(n−1) from the remaining trits.

For T independent trials, expanding one factor at a time and applying
the triangle inequality bounds the normalised absolute difference by
T L / M. With equal priors, picking the larger weight on each possible
record maximises accuracy. Its success probability is 1/2 plus one
quarter of that normalised absolute difference. Hence 75% requires

    T ≥ 8 × 625^n × (16^n + 1 + c) / 1024^n.

This lower bound grows at least as fast as 8 × (625/64)^n. The result
depends on this preparation, noise-free public labels and specified
input distribution. It is not a universal cost of high-order inference.

[Lean](Trials.lean) checks the exact distance, repeated-trial inequality,
ten-site lower bound and targeted intervention. [Tests](test_slip_trials.py)
check the arithmetic independently. Run `sh atlas/check-trials.sh` and
`sh atlas/check-tests.sh -p '*slip*.py'`.
