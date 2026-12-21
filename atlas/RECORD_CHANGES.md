# What survives when time counts visible changes?

Keep the [exact release model](RECORD_SCHEDULE.md) but discard repeated
consecutive displays. The input word is the offset from a fixed target.
Zero means correct. Each reader has a positive deadline. At the first
update the entire word becomes zero. After each deadline the corresponding
coordinates return to their original values. The joint trajectory repeats.

| Deadlines | Changes from an initial 11 | Timed hidden states | Event-only hidden states |
| --- | --- | ---: | ---: |
| 1, 2 | 11 → 00 → 10 → 11 | 5 | 4 |
| 256, 1024 | 11 → 00 → 10 → 11 | 1537 | 4 |
| 1, 1024 | 11 → 00 → 10 → 11 | 2047 | 4 |
| 1024, 1024 | 11 → 00 → 11 | 3073 | 4 |

The counts require a single reversible machine that works from every
initial word with the same hidden blank. The event version must follow
the changes in order and restore the entire start at the end of each
cycle. A constant display is represented by a fixed point, with no
observable tick. Time intervals are deliberately absent from this task.

## Exact hidden capacity

For n readers over m symbols the minimum is **m^n hidden states**.
At the first step all m^n starts share the same display, including the
stationary all-correct start. Injectivity requires distinct hidden labels.

For sufficiency, fix an initial word a. From zero each coordinate can
only be released once. If a display occurs twice within this release
pass, it also occurs at every intervening step. Thus deleting consecutive
duplicates leaves a simple path from zero to a. Close it back to zero
and fix unused displays. This gives a permutation for each a. Store
a reversibly relative to the visible word v by exchanging its label
with the blank whenever the label is that of v. Decoding uses the same
swap. The initial visible word therefore always uses the same blank.

The Lean construction composes swaps of adjacent displays. Repeated
displays contribute identity swaps. The theorem `exactSize` proves the
lower and upper bounds, including closure. It permits a global update.
It need not reproduce the original dynamics during the missing intervals.

## How much time can be inferred?

Start every coordinate at the same nonzero symbol. For readers i and j,
the deadline of i is at most the deadline of j exactly when every observed
display with j released also shows i released. This recovers every ordering
and tie even from the **set** of displays. Conversely, two schedules with
the same weak order give identical sets. Each release pass is nested,
so those sets also determine the order of changes from zero.

The theorem `identifiable` proves both directions. The nonzero start is
essential. For start 01, deadlines (1,2) and (3,2) both give 01 → 00 → 01.
The first coordinate's release leaves no visible trace.

This separates information about sequence from information about duration.
It does not derive an arrow of time, remove ordering from the microscopic
model or prove a thermodynamic saving from forgetting the intervals.
The reduced machine is allowed to solve a different observation task.

[Lean](RecordChanges.lean) and [independent tests](test_record_changes.py).
The tests compare permutations with explicitly compressed histories and
check all 625 four-reader schedules with deadlines from 1 through 5.
They produce exactly 75 distinguishable orders including ties.
Run `atlas/check-record-changes.sh` and `python3 -B -m unittest atlas/test_record_changes.py`.
