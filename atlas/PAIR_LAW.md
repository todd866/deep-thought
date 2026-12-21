# Identical two-time statistics, opposite memory outcomes

Start the [cubic cell](EXCURSION.md) at +3. Repeat either of these
15-step disturbances, starting at any cyclic offset. Each sign stands
for ±5/6 and each zero for no input.

    A   --0+-+0+0--+-++
    B   ---++-+0-0+-+0+

**A always preserves the bit. B produces a wrong read within 17 updates
for every starting offset.** Failure means a nonpositive reading at least
once. No permanent erasure is claimed.

[Lean](PairLaw.lean) verifies that the lists of ordered symbol pairs at
each of the 15 cyclic delays are permutations of one another. With a
uniform random starting offset the full two-time distributions coincide.
Consequently the cyclic autocorrelations coincide, and so do all discrete
Fourier powers by expanding the squared transform and grouping by delay.
A three-time statistic separates them. Three consecutive negatives occur
once per period in B and never in A.

The partial sums of A have range 5/3, below √3. The previous barrier
therefore applies at every starting offset. For B the first negative in
a triple leaves at most 17/12, and each further negative costs at least
3/4 while the state is positive. The next triple starts within 14 steps.
The [integer interval check](check_pair_law.py) also confirms that the
17-step deadline is attained.

## How much of the input must we read?

Choose between A and B with equal prior probabilities and a uniform,
unknown starting offset. Observe exact disturbance symbols within one
period. The task is to classify the signal, without access to the cell.
Waiting is free. Classification can occur after the first wrong read.

| Readings allowed | Fixed schedule | Adaptive, increasing times |
|---|---:|---:|
| 1 | 15/30 | 15/30 |
| 2 | 15/30 | 15/30 |
| 3 | 22/30 | 24/30 |
| 4 | 26/30 | 30/30 |
| 5 | 30/30 | 30/30 |

Lean verifies the four-reading decision tree for all 30 cases, including
its budget and time order. The table of optima comes from exact Python
enumeration. Fixed schedules can be rotated to start at zero. For each
observed word choose its more frequent source. The adaptive recurrence
tries each possible next reading, sums the optimal correct counts on
its three branches and takes the maximum, including stopping early.
Unrestricted random access achieves the same scores here. A fixed
schedule reading positions 0, 3, 6, 9 and 12 also classifies perfectly.

Run `sh atlas/check-pair-law.sh` and `python3 -B atlas/check_pair_law.py`
from the repository root. This is a finite example for a particular
nonlinear memory model and two known inputs.
