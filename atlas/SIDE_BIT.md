# One bit about the stimulus matches full input access

Keep the [trial-count experiment](TRIALS.md) unchanged. Both systems
start each independent trial with the first trit equal to 1 and every
other trit zero. The two equally likely hypotheses are retention and
reset. There are two rounds per trial.

At ten sites with c = 0 the public responses alone require at least
63,108,872,418 trials for 75% average accuracy. Recording one extra
bit per trial reduces the exact minimum to **nine**. Access to the
entire stimulus history also requires nine. This holds for the same
random input distribution, with no control over which cells arrive.

## What the bit records

Observe only the first site's second-round input cell. Record 1 if the
cell is (3,2), (3,3) or (4,2), using zero-based bins. This predicts whether
the reset system would emit label 4. Compare it with the actual response
being 4. A single mismatch establishes retention. Otherwise guess reset.

The reset system never mismatches. Under retention the only mismatches
are (4,2) and (4,3), exactly the two cells on which the full responses
differ. On all other inputs even the complete record gives the same
response under both hypotheses. The flag is computed from the input
alone. It requires knowing which site to monitor and the candidate codes.

## Exact threshold

The site cell is uniform on 25 possibilities, despite the high-order
correlation across the complete stimulus. All T trials miss the two
informative cells with probability (23/25)^T. With equal priors the
optimal success probability is

    1 − (23/25)^T / 2.

The side observation reaches this bound for every positive site count
and every nonnegative coupling parameter c. Eight trials fall below
75% and nine exceed it. Compared with [targeting the input](TEMPORAL.md),
which distinguishes the laws in one trial, most of the gap in the
ten-site example is explained by what the observer records.

The result is specific to this pair of hypotheses. It does not price
access to the input or finding the right bit. The flag is auxiliary
information outside the public response record, so there is no conflict
with the [proper marginal theorem](HIGH_ORDER.md).

[Lean](SideBit.lean) proves pointwise optimality, the exact weighted
count and the lower bound for any full-input decision rule. [Tests](test_slip_sidebit.py)
enumerate all one- and two-site stimulus pairs and short sequences.
Run `sh atlas/check-side-bit.sh` and `sh atlas/check-tests.sh -p '*slip*.py'`.
