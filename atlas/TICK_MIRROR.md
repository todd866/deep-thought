# When the next registration sets the clock

[Lean](TickMirror.lean) · [Exact checks](test_tick_mirror.py) ·
[Fixed windows](TRIGGER_REVERSAL.md) · [Mirror memory](MIRROR_PROGRAM.md)

## A constraint on computation without a regular schedule

Let F advance a state and R be an involution with F R F = R. Suppose
reflection preserves both the displayed label and whether a state
registers. Every registration has a next registration after a positive
finite gap. Gaps may differ. Write T for advancing to that next event.

The first return itself obeys T R T = R on event states. Reversing a
gap puts its events at the ends and leaves its interior silent. This
argument requires neither a probability law nor a finite state space.

Suppose a single function P predicts the next displayed label from the
current one on **every** event state. If a leads to b, reflecting the
second event gives a run from b to a. Hence P(P(a)) = a on every
realised label. A clock with three distinct consecutive readings cannot
obey such a rule. Variable waits alone cannot rescue it.

This gives a concrete choice for modelling a directed computer. Restrict
which states are prepared, allow the clock or labels to change under
reflection, or let the next label depend on further information such as
memory of the preceding label. For example a cycle ABC and its reversed
copy CBA have ambiguous successors given B alone. The last two distinct
labels uniquely determine the next label on these two cycles. The
underlying order of steps is assumed throughout.

## Where apparent direction enters

For finitely many event states give each its stationary weight μ,
invariant under reflection. Sampling events in proportion to μ makes
every finite event record as probable as its reverse, regardless of the
omitted waits. This follows by applying the mirror theorem to T.

Instead sample an underlying state according to μ and wait for the first
**strictly future** tick. Condition on reaching one. Let b(x) and d(x)
denote the full preceding and following gaps at x. The new event weight
is proportional to μ(x)b(x). Each possible starting phase belongs to
exactly one incoming gap, including the previous event and excluding x.
The Lean results unique_phase and covered establish this partition.

For a record from x through Tⁿx the reversed score uses weight
μ(x)d(Tⁿx) in place of μ(x)b(x). Thus the two outside gaps alone give
the reweighting even if the observer sees only labels. Dividing each
sample weight by b(x) and renormalising recovers event sampling. This
requires the whole preceding gap, which may be unavailable to an
observer who has just started.

## Two labels can look almost perfectly directed

Run the periodic word ABC followed by k silent steps, together with its
mirror, uniformly over both orientations and all phases. Record the next
two events. Starting on a uniformly sampled event gives six ordered
pairs equally often. Waiting from a random phase instead gives

| Pair | Count |
|---|---:|
| AB, CB | k+1 each |
| BA, BC, AC, CA | 1 each |

Given a fair coin deciding whether to reverse the clip, choose the more
frequent orientation of each pair. Accuracy is (2k+3)/(2k+6), or
99.85% at k=997. The corrected law gives 50%. Neither method changes
the dynamics. This example concerns inference, with no heat claim.

Run atlas/check-tick-mirror.sh for 13 audited theorems. The numerical
example is a counting argument checked in Python. Run python3 -B -m
unittest atlas.test_tick_mirror for exact enumeration including all 1,092
words of lengths one through six over two labels and silence, both
orientations and clips of one through five events. All-silent words
contribute no records.
