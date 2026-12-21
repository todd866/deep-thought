# The price of reading the age of a reversible memory

A [blank write](PORT_TOUR.md) already forces distinct internal states
for the successive ages of a message. Can an observer see that age on
an instrument whose reading stays the same under time reversal?

For a message readable over the next N updates and a dial allowed e
ticks of error, the exact minimum number of states **per message** is

    L = max(N + 1, 2N − 2e).

At this minimum the dial and message display must both read the same
forwards and backwards from one blank to the next. No reset deadline,
periodicity or behaviour beyond the promised N steps is imposed.

For an exact four-tick dial the forced visible sequence is

    blank   A   A   A   A   A   A   A   blank
      ·     1   2   3   4   3   2   1     ·

The two blank dial readings agree but their value is unspecified.
The return trip is a prediction of the optimal model. The dial reports
elapsed age only within its promised interval. Outside that interval
a single reading cannot distinguish the outgoing and returning phases.

## Assumptions

Each message has a distinct blank preparation. One injective F advances
the finite device, and a single involution R satisfies F R F = R. Both
the message and the integer dial are unchanged by R. The dial is a
function of the current state. There is no clock reference supplied to
it. Its error bound applies at every prepared age 1 through N. N is
positive and e is a nonnegative integer. We count internal states, with
no restriction on how the dial is implemented.

## Why the extra states are necessary

Suppose reflecting a prepared state at age i > 0 lands on another
prepared state at age j ≤ N. Advancing i more steps would reveal a
reflected blank, so i+j > N. Advance N−j steps instead. At that point
the same dial must represent ages N and i+j−N to within e. Therefore

    i + j ≥ 2N − 2e.

For each message the reflections of ages 1 through N−2e−1, when that
range is nonempty, require new states beyond the N+1 prepared phases.
The reflection is injective, so these extra states are all distinct.
Adding the counts gives L. To attain it, take one L-cycle per message,
reflect phase i to −i modulo L and show blank only at zero. At every
other phase display the message and set the dial to min(i,L−i)+e.

## What equality forces

When every state is accounted for, the reflection of age L−N must
overlap a prepared phase. The two inequalities force that phase to be
N, and the display fixes the message. Thus F^L takes each preparation
to its reflected blank. All intervening phases pair under reflection
about the midpoint. Every blank is a preparation, so the next L steps
return to the original state because R is an involution. At most two
messages can alternate on any one orbit. This connects a precision
requirement to a constraint on [programs](MIRROR_PROGRAM.md).

The result assumes discrete succession. It does not imply that time
itself reverses or that more generously sized devices must show this
pattern. A dial sensitive to orientation can simply report phase on
the original N+1 cycle, bypassing the extra cost.

[Lean](AgeMirror.lean) checks the bound, construction and equality
conditions. Run atlas/check-age-mirror.sh and python3 -B -m unittest
atlas.test_age_mirror. The independent tests enumerate pairs of
involutions R and S with F = R S for seven parameter choices through
eight states. They check feasibility by intersecting allowed dial
intervals and verify both return laws on every smallest solution.
