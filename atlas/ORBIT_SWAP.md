# A reversible clock and the cost of its preparation

The [memory threshold](ORBIT_MEMORY.md) gave an update rule for a
prepared clock. An update that works along one trajectory can still
overwrite other states. Here the forward and backward maps are
continuous inverses on the entire state space.

## The construction

The world consists of a two-sided binary input tape, one natural-number
label and the phase array. Both possible phase increments are translations.
The tape shifts one place each move, retaining the previous input at
position −1. No additional tape of overwritten labels is required.

Choose any nondecreasing unbounded label schedule g. For each label l
choose a horizon H(l) by which g exceeds l. To make a proposal from l,
use the two phases selected by H(l) to estimate the age t. Apply the
transposition of g(t) and g(t+1) to l.

Accept the proposed label only if repeating this calculation from that
label on the same snapshot proposes the original label. Thus each
snapshot partitions labels into disjoint swaps and fixed points. This
works even when the age estimate is wrong on unprepared states.

On a prepared trajectory both labels have horizons covering the current
age. Both estimates are exact and the swap succeeds. The phase shift
comes after the swap. To reverse the step, read the previous drive bit,
undo the shift, apply the same label operation and restore the tape.

Theorem reversibleClock gives a homeomorphism and continuous age
readout for every such schedule. Starting at phase zero with label g(0),
every input sequence gives label g(t) and decoded age t. The readout
uses only the label and phases. The local construction queries at most
two coordinate pairs to change the label. The choice of horizons is
mathematical and may require extra computability assumptions to implement.

## Why stationarity matters

Along every prepared trajectory the label eventually exceeds every
finite bound. Theorem escapeNull proves a general consequence of
recurrence. For any finite invariant measure and measurable nonnegative
integer observable, the set of trajectories along which the observable
tends to infinity has measure zero.

For each initial label and cutoff time, consider states that forever
exceed their initial label after that cutoff. A positive-measure set
of this kind would return to itself under an iterate longer than the
cutoff, contradicting the label condition. Countably many such sets
cover escape. Theorem preparedNull applies this to the clock under the
stated measurability and invariance assumptions.

A probability law on input tapes combined with the prescribed initial
label and phases can give perfect clock behaviour with probability one.
That preparation is nonstationary. The result neither rules out all
stationary measures on the larger space nor implies a heat or work cost.
The label has unbounded capacity, the tape is idealised, and the update
order and initial preparation are supplied. Logical reversibility alone
does not explain why this preparation was selected.

Run atlas/check-orbit-swap.sh and python3 -B -m unittest atlas/test_orbit_swap.py.
