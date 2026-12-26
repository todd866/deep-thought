# When does a clock improve a reversible observer?

A four-state reader sees five independent fair bits and reports the four
changes between successive bits. It starts in a known state. Each bit
moves the memory by a permutation selected by the bit. The display uses
the resulting memory and the next bit. Its answer leaves the memory
alone. No copy of the old bit is supplied.

| Timing supplied to the four-state reader | Best expected fraction correct |
|---|---:|
| Fixed updates and display | 25/32 = 78.125% |
| Alternating two phases, even with separate displays | 25/32 |
| Three phases, starting at phase zero | 13/16 = 81.25% |
| Arbitrary predetermined schedule | 13/16 |

A phase here is the position of a separate clock advancing once per
sample, independent of the input. The three-phase construction uses
twelve joint states. A comparison at equal data memory does not give
the two readers equal total hardware. The minimum of three phases is
specific to this four-state, four-report task and the cyclic clocks
defined here.

## The exact finite optimum

Give a correct report +1 and a wrong one −1. Fix M memory states.
Let V(h,k) be the largest expected total over h reports **summed**
over k possible starts. A uniform preparation on those starts has mean
score V(h,k)/k, for k positive. A single schedule achieves the optimum
simultaneously for all initial segments of a suitable numbering.

    V(0,k) = 0
    V(h+1,k) = max over 0 ≤ d ≤ min(k,M−k) of
               d + (V(h,k−d) + V(h,k+d))/2.

A reader trying to report the change a XOR b can be scored as guessing
a by taking its answer XOR b. Given its new memory, averaging over the
fresh sample b gives an immediate score r in [−1,1] for a=0 and −r for
a=1. The next update uses that same b. Linearity of expectation allows
the future term to be averaged separately. Lean's reduction keeps this
shared sample explicit.

The images of k starts under the two permutations have size k each.
Write k−d for the intersection size, so their union has size k+d.
The common destinations cancel from the immediate score. The d exclusive
destinations on each side contribute at most d in expectation. Summing
future values over both images counts the union once and the intersection
once more. This proves the upper bound.

For the reverse inequality, assign scores +1 and −1 to alternating
destinations. With future values v, sort the destinations separately by
v+r and v−r, greatest first. Each sorted order is one permutation.
The top k destinations of each order do at least as well as the following
two sets. Use the first k−d slots in both, then allocate the next 2d
alternately to the two inputs by sign. That attains the proposed
expression for any d. Repeat backwards from zero future values. A
decreasing prior p is a mixture of prefixes with per-site weights
pᵢ−pᵢ₊₁, ending with zero beyond the final site, so the same schedule
optimises every such prior.

## Paying for the clock

A schedule with h positive ticks can be run by one fixed reversible
machine on h × M states. Advance the phase and perform the permutation
for the previous phase. Back up the phase to recover the inverse rule.
The display can also recover which phase was used. Lean proves exact
simulation from phase zero. This construction supplies a phase origin
and an order of samples.

For the example write a permutation as four destinations in source
order 0,1,2,3. Cycle through these rows, returning to row zero at the
fourth update.

| Phase | Input 0 | Input 1 |
|---|---|---|
| 0 | 0213 | 1302 |
| 1 | 0213 | 0123 |
| 2 | 0123 | 1032 |

The executable definition in the example is checked against all 32
five-bit words. Display the parity of the updated memory XOR the next
bit. Starting phases 0, 1 and 2 give 104, 96 and 96 correct reports out
of 128 respectively. Randomising the initial phase uniformly brings
this particular reader down to 37/48, below the fixed reader's optimum.
Preparing the clock matters.

[Lean](ReferenceSchedule.lean) and the [audit](check-reference-schedule.sh)
cover the general optimum, reduction to observing changes and reversible
clock construction. The small fixed-rule and period-two ceilings are
[exact enumeration](reference_schedule.py), checked by [tests](test_reference_schedule.py).
For two phases the code examines 24⁴ pairs of input permutations across
the phases. It accumulates signed arrival counts for each phase and
destination over all words, then chooses the best sign independently
for each. Allowing an intermediate expected score cannot do better.

See [perfect reading](TRANSITION_ERRORS.md) and [lifetime advantage](FEEDBACK_CREDIT.md).
