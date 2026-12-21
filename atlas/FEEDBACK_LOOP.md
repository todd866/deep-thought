# Which observations must retain a history bit?

A reversible driver cycles through 00, 01, 11, 10. The observer sees
only the XOR of the two bits. Use that same XOR as the incoming mismatch
in the [feedback register](RECORD_FEEDBACK.md).

| Driver | Visible phase | Register before update | Register after |
|---|---|---|---|
| 00 | 0 | 0 | 0 |
| 01 | 1 | 0 | 1 |
| 11 | 0 | 1 | 1 |
| 10 | 1 | 1 | 0 |

The visible trace repeats after two steps. The register flips after two
and returns after four. Starting at 00 or 11 gives identical phase
observations forever and opposite memory at every step. With a uniform
initial phase on the four-cycle, even an unlimited visible history leaves
one bit of uncertainty about the register. A known starting register
would remove the ambiguity. A passive reader cannot infer it from this
signal alone.

## Exact criterion

Let F advance the driver, O observe it, and e give the mismatch. Seek a
single assignment r to observations that satisfies

    r(O(Fx)) = r(O(x)) XOR e(x)

for all x. This describes a consistent initialization and continued
tracking, without resetting. Form a graph with one edge from O(x) to
O(Fx) labelled e(x) for each x. Keep parallel edges and loops. A solution
exists iff every closed walk has even label parity. Walking an edge
backwards uses the same constraint. Such a walk need not be a physically
realisable history. The proof assigns one reference value per component
and propagates along paths. This is the classical signed graph balance
criterion applied to the register update.

Suppose the full driver graph is connected and has a solution m on
full states. The coarsest sufficient refinement is exactly (O(x),m(x)).
Every successful refinement must distinguish every pair this one
distinguishes. This follows because any two full solutions agree up to
one global flip. Only observations compatible with both memory values
need splitting. In the example both phases split, requiring four labels.
With several components the independent flips can affect the best merge.

[Lean](FeedbackLoop.lean) checks the criterion, its connection to the
feedback operation, the refinement result and the four-cycle including
arbitrarily long indistinguishable traces. The entropy statement follows
by counting. The example supplies a reversible clock and coupling. It
does not derive their formation, heat cost or an arrow of time.

Run atlas/check-feedback-loop.sh and python3 -B atlas/test_feedback_loop.py.
The tests compare all partitions and mismatch strings for cycles of
length one through five with direct register assignment.

[Program clock](PROGRAM_CLOCK.md) separates a fixed trace from the memory required to answer later choices of probe.
