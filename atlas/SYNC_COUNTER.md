# How long can a reversible observer stay synchronised?

[Clock readout](CLOCK_READOUT.md) showed that w = 2e+1 readings suffice to
locate the phase of an optimal clock when N > w. Let L = N+w. Now require
the observer to do the work internally. It starts in one prepared state
at an unknown phase. Its output must be blank before sample w, then
report the phase for K consecutive samples, starting with sample w.
The register alone determines the output. Each reading selects a fixed
permutation of that register. No external step count, archive, reset or
feedback to the clock is available. After the K reports anything may happen.

The exact minimum number of register states for K ≥ 1 is

    w(w+1)/2 + KL.

For w = 5 and L = 1,005, one report needs 1,020 states (10 bits).
A thousand reports need 1,005,015 states (20 bits). No fixed finite
reader can meet this contract indefinitely. A reader supplied with the
correct phase can instead advance forever on L states. The distinction
is the observable transition from blank to tracking.

## Lower bound

At age j (after j samples) index each possible trajectory by the phase i
of the next sample. This indexing is valid since phase advance is a
permutation. Reporting that next phase is equivalent to reporting the
latest phase by a fixed one-step relabelling. Lean uses the next phase.

At each age j < w take trajectories with i = 0 through j. These j+1
possibilities all see low readings until the first report. If two records
coincided, feed both the common low sequence up to the older one's first
report. Different ages would require one blank and one live output.
At equal ages distinct phases require distinct reports. Thus all these
blank records are distinct across all ages.

Live records must distinguish all L phases. Even at the same phase, two
different live ages cannot share a record. Reverse the common updates
until the younger is just before its first report. It would have to
agree with an older live record. This accounts for KL more states.

The lower bound needs only a plateau of w identical inputs. It applies
to the clipped signal and to the worst case over raw displays because
the flat example in ClockReadout has this plateau.

## Attainment

Use the clipped ramp. At each blank age j store the number of top
plateau samples seen, a value from 0 to j. At sample w let c be the
previous count. A low sample means the current phase is w−1−c, a high
sample means N+c, and a middle value v gives v+w−1. From then on keep
the phase and report age. On reachable records every per-symbol update
is one-to-one. Each partial map extends to a permutation of the same
finite register. The age is internal and charged to the memory budget.

[SyncBudget.lean](SyncBudget.lean) proves the lower bound and the finite
limit. [SyncCounter.lean](SyncCounter.lean) proves attainment with a common
initial state, including completion to permutations. The theorem is about
capacity. At a known live age only L records occur. Under uniform phase
the register then has log₂ L bits of entropy regardless of K. The capacity
overhead alone gives no growing heat or erasure bound.

Run atlas/check-sync-budget.sh, atlas/check-sync-counter.sh and
python3 -B atlas/test_sync_counter.py. The independent simulation checks
350 parameter combinations. Removing report age preserves the finite
answers but merges distinct predecessors under a common input.

[Reset with hidden age](SYNC_BATH.md) bounds the reliability of returning this observer to blank with a finite Gibbs bath.
