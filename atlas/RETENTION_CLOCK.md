# Which way does the record grow?

[Unoriented tick](UNORIENTED_TICK.md) leaves two traversals related by
reflection. Suppose an observer also sees a set of retained facts at each
vertex. Score one point when the next set strictly contains the current one.
The choice of score is an assumption about the value of retaining old facts
while learning new ones. Neither traversal gets a privileged label.

On a closed walk of m edges, let B bound the number of facts simultaneously
retained. The vocabulary can be arbitrarily large. For a chosen traversal
write G for its score and H for the opposite score. Then

    D = Bm − (B+1)G ≥ 0
    (B+1)(G−H) ≥ (B−1)m − 2D.

The first formula limits the fraction of growth steps to B/(B+1).
The second singles out a direction whenever 2D < (B−1)m. Equivalently,
growth on a strict majority of edges suffices, since G+H ≤ m.
At equality a tie is possible, as in ∅, {a}, {a,b}, {a}, ∅.

## Why a clock appears

Assign a growth edge its increase in size minus one. Assign every other
edge B plus its signed change in size. These nonnegative integers sum to D
because size changes telescope. At most D edges can violate the following rule.

* Add exactly one fact while keeping every old fact.
* Otherwise go from capacity to empty in one step.

At D = 0 every edge obeys the rule. From any position i the number retained
j steps later is (size at i + j) modulo B+1, for i+j within the walk.
Closure forces the length to be a multiple of B+1. For positive capacity,
the reverse direction scores exactly m/(B+1). Capacity one gives a tie.

For B = 2 the two blocks

    ∅ → {a} → {a,b} → ∅
    ∅ → {b} → {a,b} → ∅

can be concatenated in any order. Reading size gives the same clock.
Reading the singleton reveals a bit per block. This freedom is supplied by
the choice of walk. A deterministic machine returning to the very same
complete state would need additional hidden state or input to vary the order.

## Physical scope

The argument uses adjacency, a record interpretation and a score. Counting
individual additions versus deletions instead gives equal totals on a closed
walk. Complementing records in a fixed finite vocabulary swaps the scores.
The arrow therefore depends on which distinctions physically count as
retained. Clearing the visible set alone establishes no heat cost. The next
physical question is whether a coupling that reuses retained facts actually
favours incremental growth once the cost of clearing is included.

[Lean proofs](RetentionClock.lean) cover the edge identity, bound, defect
count, equality, margin, orientation, reverse count and clock. Run
`atlas/check-retention-clock.sh` and `python3 atlas/test_retention_clock.py`.
The latter includes Gemini-assisted exhaustive checks of labelled cycles of
lengths 1 through 5 over vocabularies of 1 through 3 facts.
