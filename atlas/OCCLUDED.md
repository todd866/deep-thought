# A blind spot in an almost complete record

Use the [ten-site experiment](TRIALS.md) with c = 0. The first trit starts
at 1 and all others at 0. Each independent trial starts afresh. An observer
knows the initial state, the two equally likely update rules and the law
of the random stimulus. It sees both public responses in full.

| Extra input information per trial | Trials for 75% average accuracy |
|---|---:|
| None | At least 63,108,872,418 |
| Everything except one distinction | At least 28,467,970 |
| [One selected bit](SIDE_BIT.md) | Exactly 9 |
| Complete inputs | Exactly 9 |

The second observer records the entire first input and every second input
cell. At the first site of the second round only, it merges (4,2) and (4,3)
into one category, preserving the other 23 categories. The third observer
records whether that cell is in {(3,2), (3,3), (4,2)}. Its bit separates
the merged cells. Neither of these two records determines the other.

## Why the distinction matters

Swap just those two cells. For every possible stimulus, retention now
has the same public response as reset on the swapped stimulus. The
masked record is unchanged by this swap. A classifier's remaining
evidence comes from differences in the probabilities of the two stimuli.

For n positive sites, the total input weight is M = 625^n (16^n + 1 + c).
The sum of absolute differences between input weights and swapped weights
is L = 4 × 48^(2n−1). Each unchanged cell contributes a factor of 48.
The switched cell contributes 4. The [repeated-trial inequality](Trials.lean)
then requires at least

    M/L = 12 × 625^n × (16^n + 1 + c) / 2304^n

independent trials, rounded up. This is a lower bound. It applies to any
additional input summary invariant under the swap, even if the classifier
combines all trials. It does not estimate the optimum for the masked case.

This result depends on the chosen laws, stimulus and starting state.
The observer with one bit has access to the relevant stimulus before
compressing it. The experiment isolates the cost of losing one specific
distinction in that compression.

[Lean](Occluded.lean) checks the swap, exact weight difference, classifier
reduction and numerical lower bound. [Tests](test_slip_occluded.py)
enumerate all one- and two-site input pairs.
Run `sh atlas/check-occluded.sh` and `sh atlas/check-tests.sh -p '*slip*.py'`.
