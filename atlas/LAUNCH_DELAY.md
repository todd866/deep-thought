# Reversible alignment by waiting

A reversible sender must produce the [nine-pulse schedule](SPARSE_CORRECTIONS.md)
over 512 transitions. It reads a four-phase clock that can start in
any phase. Its internal slot starts at zero. The sender may wait silently
for a launch condition before starting the schedule. The clock keeps
advancing. The waiting time is measured from the initial observation.

| Maximum wait in steps | Minimum sender states | If the origin must be recoverable at launch |
|---:|---:|---:|
| 0 | 511 | 511 |
| 1 | 256 | 511 |
| 2 | 256 | 511 |
| 3 or more | 128 | 511 |

Memory here excludes the clock itself. The sender and clock together
form a permutation. The task requires a silent prefix and a correct
word following the first launch. It imposes no subsequent behaviour
or unique end marker.

## General counting argument

Let A count distinct initial joint states. For each initial state choose
a delay from 0 through D, and let L count distinct joint states reached
at launch. The launch state and delay together recover the initial state
by running the permutation backwards. Hence

    A ≤ L (D+1).

For a finite target with shortest compatible cycle m, the [clock origin
bound](CLOCK_ORIGIN.md) applied to the launch states gives

    m L ≤ number of joint states.

This applies even if a separate scheduler chooses the delays. If the
origin must be recoverable from the launch state alone, L = A regardless
of how long the sender may wait. At any common elapsed time the joint
states remain distinct as well.

Here A = 4 and m = 511. With M sender slots there are 4M joint states.
The two inequalities give the table's lower bounds. In particular, below
256 slots there is room for only one launch state. All four delays must
then be different. With a deadline of three the delays are precisely
0, 1, 2 and 3 in some order. The origin is recoverable from elapsed
waiting time if that time was observed. No separate record is guaranteed.

## Matching constructions

For immediate launch use the independent 511-cycle, observing the
current phase to recover the origin at launch. This also achieves the
retention bound for every larger deadline.

For a wait of at most one or two steps, use two disjoint 512-cycles
beginning at phases 0 and 2. For a wait of at most three use one cycle
beginning at phase 0. Each cycle emits the target word and marks its
first position for launch. Each contributes 128 positions per clock phase.
Within each phase label the position just before the nearest upcoming
launch, including the launch itself, as slot zero. Number the other
positions arbitrarily. This is a fixed relabelling of a permutation.
The last three positions on every cycle emit zero. The system therefore
waits silently, without a reset, stored countdown or ongoing external cue.

This is alignment by selecting a starting event. The model assumes
discrete steps and a readable phase. It does not derive a physical
coupling law, clock formation or a thermodynamic cost.

[Lean](LaunchDelay.lean) checks the general inequalities, numerical
lower bounds and compulsory delay distinction. The [tests](test_launch_delay.py)
verify the matching cycles and all starting phases and enumerate delay
assignments for all permutations of four states. Run atlas/check-launch-delay.sh
and python3 -B atlas/test_launch_delay.py.
