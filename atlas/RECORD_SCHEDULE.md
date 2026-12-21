# When a longer hold needs fewer hidden states

Two readers must show a fixed two-bit target starting at step 1.
One reader must return to its initial value after s steps and the other
after D ≥ s steps. Once released, each shows its initial value until the
cycle repeats with period D+1. Every initial reading is allowed. One
autonomous permutation operates on the visible word and a hidden register
starting in the same blank state. The source is fixed throughout.

For D = 1024 the exact minimum hidden state count is

    1537 + 2 |s − 256|.

| Short hold s | Minimum states | Whole binary cells |
| ---: | ---: | ---: |
| 1 | 2047 | 11 |
| 256 | 1537 | 11 |
| 512 | 2049 | 12 |
| 1024 | 3073 | 12 |

The reader with the shorter deadline can stay correct longer while
the necessary hidden state count falls. This result requires **exact
release**. If the only requirement is correctness for at least s steps,
increasing s can only remove feasible machines.

## Counting distinguishable futures

Represent a match by offset zero. A visible word may have several
possible future sequences. Whenever these differ, deterministic evolution
requires distinct states even if the current display is identical.

Conversely, suppose a finite permutation of abstract states generates
the requested observations, every state is reachable from a designated
start, and distinct states have distinct future observation sequences.
Group the states by their current visible word. Within each group assign
a distinct hidden label, using the same blank label for its designated
start. Carry the permutation over to the labelled states and leave the
unused states fixed. Thus the largest group size is necessary and
sufficient. The labels can be reused across different visible words.

For these schedules the zero initial word has one constant future.
Every other word has D+1 phases. There is just one transition per cycle
from a nonzero word to zero, at the start. Locating that transition in
the future identifies the phase and the initial word. Thus none of
these abstract states can be merged.

## Which reading needs the most memory?

Take n readers with m symbols each, durations L_i ≥ 1 and M = m^n.
Write s for the shortest duration and D for the longest. At phase t
let k(t) count readers with L_i ≥ t. Define

    U = sum over t = s+1,…,D of (m^k(t) − 1).

The zero word has 1 + (M−1)s + U futures. At each positive phase the
original symbols of the readers still held are free, excluding the
all-zero start, which is already counted. A nonzero word can appear
after phase zero only once all its nonzero coordinates have been
released. A word supported on one earliest-release coordinate therefore
has the largest nonzero count, 1 + (D−s) + U. At each such phase the
held symbols are again free, now with no exclusion.

The nonzero count wins exactly when D > M s. For two binary readers,
U = D−s. The maximum is max(1+D+2s, 1+2(D−s)). The two counts balance
at s = D/4 when D is divisible by four. At equal durations the result
reduces to the [simultaneous bound](RECORD_BATCH.md).

This measures memory capacity. No heat or work follows without a
reference distribution and implementation. The state assignment can
use the whole word and need not be local.

## Verification and calculation

[RecordSchedule](RecordSchedule.lean) proves the general realisation
criterion and the unique-transition test. [DeadlineCount](DeadlineCount.lean)
now proves the full phase count and necessity and sufficiency for the
deadline model. In `exactSize`, take P = D+1, a finite nonempty index
type, a finite common alphabet with a distinguished zero and a nonzero
symbol, and any earliest index i. The proof does not require a field,
an ordering or addition of symbols.

For a visible word v, at phase t its contribution is zero if a held
coordinate is nonzero. Otherwise the contribution is m^k(t) minus one
if v is the zero word, and m^k(t) otherwise. At phase zero no coordinate
is held. Add one constant trajectory for the zero word. Lean proves that
the maximum over all words equals the larger of the counts for zero and
a single mismatch at i. It proves that this many hidden states suffice
and that fewer cannot reproduce the requested observations.

The [calculator](deadline_count.py) groups phases between successive
deadlines, where k(t) is constant. This avoids enumerating words or
iterating through a long period. From the repository root, run

```python
from atlas.deadline_count import loads
result = loads([256, 1024], symbols=2)
assert result.matched == result.largest_mismatch == result.states == 1537
assert result.binary_cells == 11
```

The grouped arithmetic and Python implementation are separate from the
Lean phase sum. [Machine tests](test_record_schedule.py) build actual
permutations and check the counts and table. [Calculator tests](test_deadline_count.py)
compare both counts with those machines for all 125 sorted schedules
of one through four deadlines from 1 through 5, for each of 2, 3 and 4
symbols. Additional checks include a deadline of 10^100.

Run `atlas/check-record-schedule.sh`, `atlas/check-deadline-count.sh` and
`python3 -B -m unittest atlas/test_record_schedule.py atlas/test_deadline_count.py`.
