# What is an event count worth?

A reversible device receives a sequence of yes and no events. It can be
asked for the majority at any point up to a known horizon N. Either
answer is allowed at a tie. The device applies the same reversible update
for each occurrence of a given input. Compare two readers of its state.

| Maximum events | Reader knows how many occurred | Reader gets the state alone |
|---:|---:|---:|
| 3 | 4 states | 7 states |
| 9 | 10 states | 19 states |
| 99 | 100 states | 199 states |

For odd N ≥ 3 the exact costs are N+1 and 2N+1 states. The second bound
holds for even horizons ≥ 4 too. This is close to a factor of two in
states, or one bit of internal capacity. The cost of supplying a count
externally is excluded. The theorem compares information interfaces,
not total energy costs.

## The two constructions

With the count, record only yes events modulo N+1. The reader doubles
that number and compares it to the number of events so far. At the odd
endpoint the [fixed-length lower bound](REVERSIBLE_MAJORITY.md) still
applies, since the additional input to the reader is then constant.

Without the count, a dial advances on yes and retreats on no. With 2N+1
positions the signed margin from −N to N is unambiguous. A yes followed
by a no returns the dial to its starting position. It can give the right
answer without retaining how much activity took place.

## Why fewer positions cannot work

In a run of identical events, returning to the start after k events with
2 ≤ k < N would let one opposite event reverse the answer despite still
being outnumbered. A return after one event implies a return after two.
Reversibility lets us cancel a common suffix, so the first N positive
lengths of each pure run all have different states. The two runs also
have opposite answers. That accounts for 2N states.

Suppose those states exhaust the machine. Its initial state must then
occur on one pure run, say yes. Every predecessor under yes of any
yes-labelled state must itself be yes-labelled. This follows by undoing
one step of the pure run, including the step from the initial state.
But no, yes, yes must end on the yes side. Undoing the last two events
would put the single no there too. This contradiction forces one more state.

[Lean](AnytimeMajority.lean) proves both constructions, both lower bounds
and impossibility for unbounded streams with finite state. The proof
assumes ordered interactions and fixed input-controlled reversible updates.
It gives no duration to an interaction and does not derive physical time.
[Tests](test_anytime_majority.py) also exhibit the two-event exception and
exhaust the 518,400 pairs of six-state permutations at horizon three.

Run `sh atlas/check-anytime-majority.sh` and
`sh atlas/check-tests.sh -p '*majority.py'`.
