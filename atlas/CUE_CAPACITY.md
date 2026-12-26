# Exact reversible memory with partial feedback

The [return criterion](CUE_RETURN.md) tests whether a finite controller
can run forever. Here is the finite-horizon answer, including when
different completion reports leave overlapping sets of cues unresolved.

Let P be the number of possible cues and K the largest number of distinct
cues compatible with any single report. Starting from one prepared state,
the exact minimum for N ≥ 1 rounds is

    P × K^(N−1) states.

Every round can present any permitted cue/report pair independently of
the past. The controller applies a fixed permutation selected by the cue,
displays that cue, then applies a fixed permutation selected by the report.
The final state need not be blank. These are internal states, excluding
the source and the external signals controlling the two permutations.

## Why overlapping reports matter

Take three cues A, B and C. The possible reports are AB, AC and BC.
Each names a pair containing the true cue. Every pair is confusable
somewhere, so any single report-independent binary labelling collapses
a pair. Yet after seeing the report the controller can use a different
labelling for each pair. A is first in AB and AC. B is second in AB
and first in BC. Only one unresolved bit per previous round remains.

| Ten rounds, three possible cues | Minimum states |
|---|---:|
| Report identifies the cue | 3 |
| Pair reports AB, AC, BC | 1,536 |
| Report reveals nothing | 59,049 |

## Proof

For the first N−1 rounds, restrict inputs to one report attaining K.
Undoing each finish, reading the cue and reversing the write separates
all K^(N−1) histories. Now allow all P cues on the last write. The
display separates different cues, and injectivity preserves the earlier
histories for each cue. Count states before the last report.

For attainment, use a cue row and a column numbered from 0 through
K^(N−1)−1. Start on a designated blank row, which is itself a cue,
at column zero. Write by swapping that row with the requested cue.
For each report, assign its compatible cues distinct digits below K.
The report permutation sends a displayed row and column j to the
blank row and column K j + digit whenever the result fits. This partial
map is injective for that report and extends to a permutation of the
whole state space. The column fits after each of the first N−1 reports.
No clock or round-dependent permutation is needed.

The result measures worst-case exact capacity. It makes no distributional
assumption and supplies no heat estimate. Generalisation to correlated
admissible histories requires a separate argument.

[Lean proof](CueCapacity.lean) uses the existing CueReturn definition of
Works and SyncCounter permutation extension. Run `atlas/check-cue-capacity.sh`
and `python3 atlas/test_cue_capacity.py`. The Gemini-assisted test checks
32 family/horizon combinations by enumerating reachable states, including
the first failing round for K > 1.
